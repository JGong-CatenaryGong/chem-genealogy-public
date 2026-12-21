/-
Interface copy — RIGHT theory (read-only).

Source: TH-000253 "Nonadiabatic Crossing and Funnel Dynamics"
theory_version = 1, submission_id = sub_df6311ed12c403a25d18f1e2,
repo_commit = 243574085954e712e1a44693d4ac94ae7694e8a2,
repo_path = theories/TH-000253/v1/submissions/sub_df6311ed12c403a25d18f1e2.

Verbatim concatenation of the accepted artifact's `Definitions.lean`,
`Statements.lean` and `Proofs/Witness.lean` (in dependency order); only the
local `import` lines were hoisted to the top and the trivial `Proofs.lean`
import umbrella was skipped. No declaration name or signature is changed and
no proof is edited.
-/

import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! ## Source file: `Definitions.lean` -/
/-
Definitions for TH-000253: Nonadiabatic Crossing and Funnel Dynamics.

The card specifies a population-level Markov model in which attempt times form a
homogeneous Poisson process of rate `ν > 0`, each attempt has an independent
Landau–Zener reference-diabatic probability `P_dia = exp(-γ)`, and the selected
funnel-passage probability per attempt is `p = 1 - exp(-γ)`.  This file defines
the Landau–Zener exponent `γ`, the per-attempt probabilities, the discrete
survival and cumulative-passage probabilities, the geometric attempt-count mass
whose mean is the mean number of attempts, the effective funnel hazard
`k_f = ν p`, the continuous-time survival function, and the mean first-passage
time.

The kernel is reused through `ChemLean.Kernel.SIUnit` for units and
`ChemLean.Kernel.QuantityConvention` for symbol/unit/reference records.  No
coherent dynamics, memory, non-Poisson attempt times or outcome correlations
are represented.
-/

namespace AIEDYN

open Real

noncomputable section

/-! ## Units and convention records -/

/-- The dimensionless unit `1`, used for probabilities and the LZ exponent. -/
def dimensionlessUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.dimensionless :=
  ⟨"1", 1, by norm_num⟩

/-- The inverse-second unit `s^-1`, reused from the kernel hertz record. -/
def inverseSecondUnit : ChemLean.Kernel.SIUnit ChemLean.Kernel.Dimension.frequency :=
  ChemLean.Kernel.SIUnit.hertz

/-- Convention record for the Poisson attempt rate `ν`. -/
def attemptRateConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "ν"
    unit := "s^-1"
    reference := "homogeneous Poisson attempt process; time measured in s" }

/-- Convention record for the dimensionless Landau–Zener exponent `γ`. -/
def exponentConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "γ"
    unit := "1"
    reference := "linear two-state Landau–Zener exponent γ = 2π V^2 / (ħ |α|)" }

/-- Convention record for the per-attempt passage probability `p`. -/
def passageProbConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "p"
    unit := "1"
    reference := "selected funnel-passage probability per independent attempt" }

/-- Convention record for the discrete survival probability `S_n`. -/
def survivalAfterConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "S_n"
    unit := "1"
    reference := "no-passage probability after n independent attempts; S_0 = 1" }

/-- Convention record for the effective funnel hazard `k_f`. -/
def hazardConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "k_f"
    unit := "s^-1"
    reference := "effective first-passage hazard from Poisson thinning, k_f = ν p" }

/-- Convention record for the continuous-time survival function `S(t)`. -/
def survivalTimeConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "S(t)"
    unit := "1"
    reference := "population-level survival probability; S(0) = 1, time in s" }

/-- Convention record for the mean first-passage time `τ_f`. -/
def meanTimeConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "τ_f"
    unit := "s"
    reference := "mean first-passage time of the effective exponential survival law" }

/-! ## Landau–Zener and funnel definitions -/

/-- The linear two-state Landau–Zener exponent
`γ = 2π V² / (ħ |α|)`, where `V` is the electronic coupling, `ħ` the reduced
Planck constant and `α = d(E₁ - E₂)/dt` the sweep rate at the crossing. -/
def gammaOf (V hbar alpha : ℝ) : ℝ :=
  2 * Real.pi * V ^ 2 / (hbar * |alpha|)

/-- The reference-diabatic probability per attempt, `P_dia = exp(-γ)`. -/
def pdia (gamma : ℝ) : ℝ :=
  Real.exp (-gamma)

/-- The selected funnel-passage probability per attempt, `p = 1 - P_dia`. -/
def passageProb (gamma : ℝ) : ℝ :=
  1 - pdia gamma

/-- The no-passage survival probability after `n` independent attempts,
`S_n = P_dia^n`. -/
def survivalAfter (gamma : ℝ) (n : ℕ) : ℝ :=
  (pdia gamma) ^ n

/-- The cumulative passage probability after `n` attempts, `1 - S_n`. -/
def cumulativePassage (gamma : ℝ) (n : ℕ) : ℝ :=
  1 - survivalAfter gamma n

/-- Probability mass that the first selected passage occurs on attempt `n + 1`
(that is, after exactly `n` failed attempts): `P_dia^n p`. -/
def firstPassageMass (gamma : ℝ) (n : ℕ) : ℝ :=
  survivalAfter gamma n * passageProb gamma

/-- Mean number of attempts to first passage, counting the successful attempt:
`∑_{n ≥ 0} (n + 1) P_dia^n p`. -/
def meanAttempts (gamma : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) * firstPassageMass gamma n

/-- The effective funnel hazard from Poisson thinning, `k_f = ν p`. -/
def funnelHazard (nu gamma : ℝ) : ℝ :=
  nu * passageProb gamma

/-- The continuous-time survival function `S(t) = exp(-k_f t)`. -/
def survivalTime (nu gamma t : ℝ) : ℝ :=
  Real.exp (-(funnelHazard nu gamma) * t)

/-- The mean first-passage time of the effective exponential law,
`τ_f = 1 / k_f`. -/
def meanFirstPassageTime (nu gamma : ℝ) : ℝ :=
  (funnelHazard nu gamma)⁻¹

/-- The Poisson probability mass for `n` attempts during time `t` at rate `ν`:
`exp(-ν t) (ν t)^n / n!`. -/
def poissonAttemptWeight (nu t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(nu * t)) * (nu * t) ^ n / (n.factorial : ℝ)

/-- The no-passage probability obtained by Poisson thinning: average `S_n`
against the Poisson law of the number of attempts by time `t`. -/
def poissonNoPassage (nu gamma t : ℝ) : ℝ :=
  ∑' n : ℕ, poissonAttemptWeight nu t n * survivalAfter gamma n

end

end AIEDYN


/-! ## Source file: `Statements.lean` -/
/-
Statements and proofs for TH-000253: Nonadiabatic Crossing and Funnel Dynamics.

The card converts a single nonadiabatic crossing probability into an effective
funnel rate through independent outcomes at Poisson-distributed attempt times.
This file proves the population-level facts:

* positivity of the Landau–Zener exponent `γ = 2π V²/(ħ|α|)`;
* `p = 1 - exp(-γ) > 0`, `S_n = exp(-nγ)` and cumulative passage `1 - S_n`;
* the geometric attempt count has mean `1/p`;
* the effective hazard `k_f = ν p`, its positivity and strict increase with `ν`;
* the exponential survival function `S(t) = exp(-k_f t)`, its derivative and
  its integral representation `τ_f = ∫_0^∞ S(t) dt = 1/k_f`;
* the Poisson-thinning identity `∑_n P(Poisson(νt)=n) S_n = exp(-k_f t)`.

The artifact remains at the population level and does not assert coherent
multiple crossings, memory, dephasing, outcome correlations, non-Poisson or
regularly spaced attempt times, or that aggregation controls `ν` or `γ`.
-/

set_option linter.unusedVariables false

namespace AIEDYN

open Real
open scoped Topology

noncomputable section

/-! ## Landau–Zener exponent and per-attempt probabilities -/

/-- For nonzero coupling `V`, positive `ħ`, and nonzero sweep rate `α`, the
Landau–Zener exponent `γ = 2π V²/(ħ|α|)` is positive. -/
theorem gammaOf_pos {V hbar alpha : ℝ} (hV : V ≠ 0) (hhbar : 0 < hbar)
    (halpha : |alpha| > 0) : 0 < gammaOf V hbar alpha := by
  unfold gammaOf
  have hV2 : 0 < V ^ 2 := sq_pos_of_ne_zero hV
  have hden : 0 < hbar * |alpha| := mul_pos hhbar halpha
  have hnum : 0 < 2 * Real.pi * V ^ 2 :=
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hV2
  exact div_pos hnum hden

/-- The reference-diabatic probability `P_dia = exp(-γ)` is positive. -/
theorem pdia_pos (gamma : ℝ) : 0 < pdia gamma :=
  Real.exp_pos _

/-- For positive `γ`, the reference-diabatic probability is strictly below one. -/
theorem pdia_lt_one {gamma : ℝ} (hgamma : 0 < gamma) : pdia gamma < 1 := by
  unfold pdia
  rw [Real.exp_lt_one_iff]
  linarith

/-- For positive `γ`, the selected funnel-passage probability `p = 1 - exp(-γ)`
is positive. -/
theorem passageProb_pos {gamma : ℝ} (hgamma : 0 < gamma) : 0 < passageProb gamma := by
  unfold passageProb
  linarith [pdia_lt_one hgamma]

/-- The selected funnel-passage probability is always below one. -/
theorem passageProb_lt_one (gamma : ℝ) : passageProb gamma < 1 := by
  unfold passageProb
  linarith [pdia_pos gamma]

/-- The no-passage probability `S_n = P_dia^n` is positive for every `n`. -/
theorem survivalAfter_pos (gamma : ℝ) (n : ℕ) : 0 < survivalAfter gamma n :=
  pow_pos (pdia_pos gamma) n

/-- After `n` independent attempts, `S_n = exp(-nγ)`. -/
theorem survivalAfter_eq_exp (gamma : ℝ) (n : ℕ) :
    survivalAfter gamma n = Real.exp (-(n * gamma)) := by
  unfold survivalAfter pdia
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- The cumulative passage probability after `n` attempts is `1 - exp(-nγ)`. -/
theorem cumulativePassage_eq_exp (gamma : ℝ) (n : ℕ) :
    cumulativePassage gamma n = 1 - Real.exp (-(n * gamma)) := by
  unfold cumulativePassage
  rw [survivalAfter_eq_exp]

/-- For positive `γ` and at least one attempt, the survival probability is
strictly below one. -/
theorem survivalAfter_lt_one {gamma : ℝ} (hgamma : 0 < gamma) {n : ℕ} (hn : 0 < n) :
    survivalAfter gamma n < 1 := by
  rw [survivalAfter_eq_exp]
  rw [Real.exp_lt_one_iff]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith [mul_pos hn' hgamma]

/-- For positive `γ` and at least one attempt, the cumulative passage
probability is positive. -/
theorem cumulativePassage_pos {gamma : ℝ} (hgamma : 0 < gamma) {n : ℕ} (hn : 0 < n) :
    0 < cumulativePassage gamma n := by
  unfold cumulativePassage
  linarith [survivalAfter_lt_one hgamma hn]

/-- The cumulative passage probability is always strictly below one. -/
theorem cumulativePassage_lt_one (gamma : ℝ) (n : ℕ) : cumulativePassage gamma n < 1 := by
  unfold cumulativePassage
  linarith [survivalAfter_pos gamma n]

/-- For positive `γ`, the cumulative passage probability is nonnegative. -/
theorem cumulativePassage_nonneg {gamma : ℝ} (hgamma : 0 < gamma) (n : ℕ) :
    0 ≤ cumulativePassage gamma n := by
  unfold cumulativePassage
  have hle : survivalAfter gamma n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with hzero | hpos
    · subst hzero
      simp [survivalAfter]
    · exact le_of_lt (survivalAfter_lt_one hgamma hpos)
  linarith

/-! ## Geometric first-passage count and mean attempts -/

/-- The geometric first-passage masses `P_dia^n p` have total mass one. -/
theorem firstPassageMass_hasSum_one {gamma : ℝ} (hgamma : 0 < gamma) :
    HasSum (firstPassageMass gamma) 1 := by
  have hq0 : 0 ≤ pdia gamma := le_of_lt (pdia_pos gamma)
  have hq1 : pdia gamma < 1 := pdia_lt_one hgamma
  have hgeom := hasSum_geometric_of_lt_one hq0 hq1
  have hmul := hgeom.mul_right (passageProb gamma)
  have hsum : (1 - pdia gamma)⁻¹ * passageProb gamma = 1 := by
    unfold passageProb
    have hp0 : (1 - pdia gamma) ≠ 0 := by
      linarith [pdia_lt_one hgamma]
    field_simp [hp0]
  convert hmul using 1
  · ext n
    rfl
  · exact hsum.symm

/-- For positive `γ`, every geometric first-passage mass is positive. -/
theorem firstPassageMass_pos {gamma : ℝ} (hgamma : 0 < gamma) (n : ℕ) :
    0 < firstPassageMass gamma n :=
  mul_pos (survivalAfter_pos gamma n) (passageProb_pos hgamma)

/-- The mean number of attempts to first passage is `1/p`. -/
theorem meanAttempts_eq_inv {gamma : ℝ} (hgamma : 0 < gamma) :
    meanAttempts gamma = (passageProb gamma)⁻¹ := by
  set q : ℝ := pdia gamma
  set p : ℝ := passageProb gamma
  have hq0 : 0 ≤ q := le_of_lt (pdia_pos gamma)
  have hq1 : q < 1 := pdia_lt_one hgamma
  have hp : p = 1 - q := rfl
  have hp0 : p ≠ 0 := ne_of_gt (passageProb_pos hgamma)
  have hnorm : Summable fun n : ℕ => ‖q ^ n‖ := by
    have hEq : (fun n : ℕ => ‖q ^ n‖) = fun n : ℕ => q ^ n := by
      funext n
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 n)]
    rw [hEq]
    exact summable_geometric_of_lt_one hq0 hq1
  have hcauchy :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm hnorm
      (f := fun n : ℕ => q ^ n) (g := fun n : ℕ => q ^ n)
  have hcoef : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), q ^ k * q ^ (n - k)) = ((n : ℝ) + 1) * q ^ n := by
    intro n
    have hterm : ∀ k ∈ Finset.range (n + 1), q ^ k * q ^ (n - k) = q ^ n := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← pow_add]
      congr 1
      omega
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hweighted : ∑' n : ℕ, ((n : ℝ) + 1) * q ^ n = ((1 - q)⁻¹) ^ 2 := by
    have hsq : (∑' n : ℕ, q ^ n) * (∑' n : ℕ, q ^ n) =
        ∑' n : ℕ, ((n : ℝ) + 1) * q ^ n := by
      rw [hcauchy]
      apply tsum_congr
      intro n
      exact hcoef n
    calc ∑' n : ℕ, ((n : ℝ) + 1) * q ^ n
        = (∑' n : ℕ, q ^ n) * (∑' n : ℕ, q ^ n) := hsq.symm
      _ = (1 - q)⁻¹ * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]
      _ = ((1 - q)⁻¹) ^ 2 := by ring
  have hmean : meanAttempts gamma =
      ∑' n : ℕ, p * (((n : ℝ) + 1) * q ^ n) := by
    unfold meanAttempts firstPassageMass survivalAfter
    apply tsum_congr
    intro n
    rw [show pdia gamma = q from rfl, show passageProb gamma = p from rfl]
    ring
  calc meanAttempts gamma
      = ∑' n : ℕ, p * (((n : ℝ) + 1) * q ^ n) := hmean
    _ = p * ∑' n : ℕ, ((n : ℝ) + 1) * q ^ n := by rw [tsum_mul_left]
    _ = p * ((1 - q)⁻¹) ^ 2 := by rw [hweighted]
    _ = p⁻¹ := by
        rw [← hp]
        field_simp [hp0]

/-- The mean number of attempts is positive. -/
theorem meanAttempts_pos {gamma : ℝ} (hgamma : 0 < gamma) : 0 < meanAttempts gamma := by
  rw [meanAttempts_eq_inv hgamma]
  exact inv_pos.mpr (passageProb_pos hgamma)

/-! ## Effective hazard, continuous survival and mean first-passage time -/

/-- The effective funnel hazard is `ν (1 - exp(-γ))`. -/
theorem funnelHazard_eq_exp (nu gamma : ℝ) :
    funnelHazard nu gamma = nu * (1 - Real.exp (-gamma)) := by
  unfold funnelHazard passageProb pdia
  rfl

/-- For positive `ν` and `γ`, the effective funnel hazard is positive. -/
theorem funnelHazard_pos {nu gamma : ℝ} (hnu : 0 < nu) (hgamma : 0 < gamma) :
    0 < funnelHazard nu gamma := by
  unfold funnelHazard
  exact mul_pos hnu (passageProb_pos hgamma)

/-- Sharing `γ`, a larger attempt rate gives a strictly larger effective
funnel hazard. -/
theorem funnelHazard_strictMono_nu {gamma nu1 nu2 : ℝ} (hgamma : 0 < gamma)
    (hlt : nu1 < nu2) : funnelHazard nu1 gamma < funnelHazard nu2 gamma := by
  unfold funnelHazard
  exact mul_lt_mul_of_pos_right hlt (passageProb_pos hgamma)

/-- Card form of the environment comparison: with common `γ` and
`0 < ν_agg < ν_sol`, the aggregated environment has the smaller hazard. -/
theorem hazard_agg_lt_sol {gamma nuAgg nuSol : ℝ} (hgamma : 0 < gamma)
    (hnuAgg : 0 < nuAgg) (hlt : nuAgg < nuSol) :
    funnelHazard nuAgg gamma < funnelHazard nuSol gamma :=
  funnelHazard_strictMono_nu hgamma hlt

/-- The mean first-passage time is `1/k_f`. -/
theorem meanFirstPassageTime_eq_inv (nu gamma : ℝ) :
    meanFirstPassageTime nu gamma = (funnelHazard nu gamma)⁻¹ := by
  unfold meanFirstPassageTime
  rfl

/-- For positive `ν` and `γ`, the mean first-passage time is positive. -/
theorem meanFirstPassageTime_pos {nu gamma : ℝ} (hnu : 0 < nu) (hgamma : 0 < gamma) :
    0 < meanFirstPassageTime nu gamma := by
  unfold meanFirstPassageTime
  exact inv_pos.mpr (funnelHazard_pos hnu hgamma)

/-- The continuous-time survival function starts at one. -/
theorem survivalTime_zero (nu gamma : ℝ) : survivalTime nu gamma 0 = 1 := by
  unfold survivalTime
  simp

/-- The continuous-time survival function is positive. -/
theorem survivalTime_pos (nu gamma t : ℝ) : 0 < survivalTime nu gamma t :=
  Real.exp_pos _

/-- For positive hazard and positive time, the survival function is strictly
below one. -/
theorem survivalTime_lt_one {nu gamma : ℝ} (hnu : 0 < nu) (hgamma : 0 < gamma)
    {t : ℝ} (ht : 0 < t) : survivalTime nu gamma t < 1 := by
  unfold survivalTime
  rw [Real.exp_lt_one_iff]
  have hk : 0 < funnelHazard nu gamma := funnelHazard_pos hnu hgamma
  nlinarith [mul_pos hk ht]

/-- The continuous-time survival function satisfies `S'(t) = -k_f S(t)`. -/
theorem survivalTime_hasDerivAt (nu gamma t : ℝ) :
    HasDerivAt (survivalTime nu gamma)
      (-(funnelHazard nu gamma) * survivalTime nu gamma t) t := by
  have hlin : HasDerivAt (fun x : ℝ => (-(funnelHazard nu gamma)) * x)
      (-(funnelHazard nu gamma)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(funnelHazard nu gamma))
  have hexp := hlin.exp
  convert hexp using 1
  · rfl
  · unfold survivalTime
    ring

/-- The mean first-passage time equals the time integral of the survival
function, `∫_0^∞ S(t) dt = 1/k_f`. -/
theorem survivalTime_integral_eq_meanFirstPassageTime {nu gamma : ℝ}
    (hnu : 0 < nu) (hgamma : 0 < gamma) :
    ∫ t in Set.Ioi (0 : ℝ), survivalTime nu gamma t = meanFirstPassageTime nu gamma := by
  have hk : 0 < funnelHazard nu gamma := funnelHazard_pos hnu hgamma
  have hneg : -(funnelHazard nu gamma) < 0 := neg_lt_zero.mpr hk
  have hfun : survivalTime nu gamma = fun t : ℝ => Real.exp ((-(funnelHazard nu gamma)) * t) := by
    funext t
    rfl
  rw [hfun, integral_exp_mul_Ioi hneg 0]
  unfold meanFirstPassageTime
  simp only [mul_zero, Real.exp_zero]
  field_simp [ne_of_gt hk]

/-! ## Poisson thinning -/

/-- Poisson thinning: averaging the discrete survival probabilities against
the Poisson law of the number of attempts by time `t` gives `exp(-k_f t)`. -/
theorem poissonNoPassage_eq_survivalTime {nu gamma t : ℝ} (hgamma : 0 < gamma) :
    poissonNoPassage nu gamma t = survivalTime nu gamma t := by
  set mu : ℝ := nu * t
  set q : ℝ := pdia gamma
  set p : ℝ := passageProb gamma
  have hp : p = 1 - q := rfl
  have hhas : HasSum (fun n : ℕ => (mu * q) ^ n / (n.factorial : ℝ)) (Real.exp (mu * q)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (mu * q)
    simpa [Real.exp_eq_exp_ℝ] using h
  have hterm : ∀ n : ℕ,
      poissonAttemptWeight nu t n * survivalAfter gamma n =
        Real.exp (-mu) * ((mu * q) ^ n / (n.factorial : ℝ)) := by
    intro n
    unfold poissonAttemptWeight survivalAfter pdia
    rw [show nu * t = mu from rfl, show Real.exp (-gamma) = q from rfl]
    rw [mul_pow]
    ring
  calc poissonNoPassage nu gamma t
      = ∑' n : ℕ, Real.exp (-mu) * ((mu * q) ^ n / (n.factorial : ℝ)) := by
          apply tsum_congr
          intro n
          exact hterm n
    _ = Real.exp (-mu) * ∑' n : ℕ, (mu * q) ^ n / (n.factorial : ℝ) := by
          rw [tsum_mul_left]
    _ = Real.exp (-mu) * Real.exp (mu * q) := by
          rw [hhas.tsum_eq]
    _ = Real.exp (-mu + mu * q) := by
          rw [← Real.exp_add]
    _ = Real.exp (-(mu * p)) := by
          congr 1
          rw [hp]
          ring
    _ = survivalTime nu gamma t := by
          unfold survivalTime
          congr 1
          unfold funnelHazard
          dsimp [mu, p]
          ring

/-! ## Main population-level summary -/

/-- Main population-level summary of the funnel model.  Starting from nonzero
electronic coupling `V`, positive `ħ`, nonzero sweep rate `α = d(E₁-E₂)/dt`
and positive attempt rate `ν`, the Landau–Zener exponent `γ = 2πV²/(ħ|α|)` is
positive; the per-attempt passage probability is `p = 1 - exp(-γ)`; the
survival and cumulative passage probabilities are `exp(-nγ)` and
`1 - exp(-nγ)`; the geometric mean number of attempts is `1/p`; the effective
hazard is `k_f = ν(1 - exp(-γ))`; the continuous-time survival function is
positive; the mean first-passage time is `1/k_f`; and two environments sharing
`γ` with `0 < ν_agg < ν_sol` satisfy `k_{f,agg} < k_{f,sol}`.  The Poisson-
thinning identity is supplied separately as
`poissonNoPassage_eq_survivalTime`, and the time-integral representation of
`τ_f` as `survivalTime_integral_eq_meanFirstPassageTime`. -/
theorem funnel_model_summary {V hbar alpha nu : ℝ}
    (hV : V ≠ 0) (hhbar : 0 < hbar) (halpha : |alpha| > 0) (hnu : 0 < nu) :
    0 < gammaOf V hbar alpha ∧
    0 < passageProb (gammaOf V hbar alpha) ∧
    passageProb (gammaOf V hbar alpha) < 1 ∧
    (∀ n : ℕ, survivalAfter (gammaOf V hbar alpha) n =
      Real.exp (-(n * gammaOf V hbar alpha))) ∧
    (∀ n : ℕ, cumulativePassage (gammaOf V hbar alpha) n =
      1 - Real.exp (-(n * gammaOf V hbar alpha))) ∧
    meanAttempts (gammaOf V hbar alpha) =
      (passageProb (gammaOf V hbar alpha))⁻¹ ∧
    funnelHazard nu (gammaOf V hbar alpha) =
      nu * (1 - Real.exp (-(gammaOf V hbar alpha))) ∧
    0 < funnelHazard nu (gammaOf V hbar alpha) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < survivalTime nu (gammaOf V hbar alpha) t) ∧
    meanFirstPassageTime nu (gammaOf V hbar alpha) =
      (nu * (1 - Real.exp (-(gammaOf V hbar alpha))))⁻¹ ∧
    (∀ {nuAgg nuSol : ℝ}, 0 < nuAgg → nuAgg < nuSol →
      funnelHazard nuAgg (gammaOf V hbar alpha) <
        funnelHazard nuSol (gammaOf V hbar alpha)) := by
  set gamma := gammaOf V hbar alpha
  have hgamma : 0 < gamma := gammaOf_pos hV hhbar halpha
  refine ⟨hgamma, passageProb_pos hgamma, passageProb_lt_one gamma, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact survivalAfter_eq_exp gamma n
  · intro n
    exact cumulativePassage_eq_exp gamma n
  · exact meanAttempts_eq_inv hgamma
  · exact funnelHazard_eq_exp nu gamma
  · exact funnelHazard_pos hnu hgamma
  · intro t ht
    exact survivalTime_pos nu gamma t
  · rw [meanFirstPassageTime_eq_inv, funnelHazard_eq_exp]
  · intro nuAgg nuSol hnuAgg hlt
    exact hazard_agg_lt_sol hgamma hnuAgg hlt

end

end AIEDYN


/-! ## Source file: `Proofs/Witness.lean` -/
/-
Concrete non-vacuity witnesses for TH-000253.

The choice `γ = log 2` gives `P_dia = 1/2`, `p = 1/2`, `S_n = 2^{-n}`, and
with attempt rate `ν = 2` gives `k_f = 1` and `τ_f = 1`.  These are exact
values, so the population-level summary is not vacuous.  The choice
`ν_agg = 1 < ν_sol = 2` with the same `γ` gives `k_{f,agg} = 1/2 < 1 = k_{f,sol}`.
-/

set_option linter.unusedVariables false

namespace AIEDYN

open Real

noncomputable section

/-- `log 2` is positive. -/
theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

/-- At `γ = log 2`, the reference-diabatic probability is exactly `1/2`. -/
theorem pdia_log_two : pdia (Real.log 2) = (1 : ℝ) / 2 := by
  unfold pdia
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- At `γ = log 2`, the selected funnel-passage probability is exactly `1/2`. -/
theorem passageProb_log_two : passageProb (Real.log 2) = (1 : ℝ) / 2 := by
  unfold passageProb
  rw [pdia_log_two]
  norm_num

/-- At `γ = log 2`, the mean number of attempts is exactly `2`. -/
theorem meanAttempts_log_two : meanAttempts (Real.log 2) = 2 := by
  rw [meanAttempts_eq_inv log_two_pos, passageProb_log_two]
  norm_num

/-- At `γ = log 2` and `ν = 1`, the effective hazard is exactly `1/2`. -/
theorem funnelHazard_one_log_two : funnelHazard 1 (Real.log 2) = (1 : ℝ) / 2 := by
  unfold funnelHazard
  rw [passageProb_log_two]
  norm_num

/-- At `γ = log 2` and `ν = 2`, the effective hazard is exactly `1`. -/
theorem funnelHazard_two_log_two : funnelHazard 2 (Real.log 2) = 1 := by
  unfold funnelHazard
  rw [passageProb_log_two]
  norm_num

/-- At `γ = log 2` and `ν = 2`, the mean first-passage time is exactly `1`. -/
theorem meanFirstPassageTime_two_log_two :
    meanFirstPassageTime 2 (Real.log 2) = 1 := by
  unfold meanFirstPassageTime
  rw [funnelHazard_two_log_two]
  norm_num

/-- The aggregated environment with `ν = 1` has the smaller hazard than the
solution environment with `ν = 2` at the common `γ = log 2`. -/
theorem witness_hazard_order :
    funnelHazard 1 (Real.log 2) < funnelHazard 2 (Real.log 2) := by
  rw [funnelHazard_one_log_two, funnelHazard_two_log_two]
  norm_num

/-- After three attempts at `γ = log 2`, the survival probability is `1/8`. -/
theorem survivalAfter_log_two_three :
    survivalAfter (Real.log 2) 3 = (1 : ℝ) / 8 := by
  unfold survivalAfter
  rw [pdia_log_two]
  norm_num

/-- After three attempts at `γ = log 2`, the cumulative passage probability is
`7/8`. -/
theorem cumulativePassage_log_two_three :
    cumulativePassage (Real.log 2) 3 = (7 : ℝ) / 8 := by
  unfold cumulativePassage
  rw [survivalAfter_log_two_three]
  norm_num

/-- A concrete positive Landau–Zener exponent: `V = ħ = α = 1` gives `γ = 2π`. -/
theorem witness_gammaOf_value : gammaOf (1 : ℝ) 1 1 = 2 * Real.pi := by
  unfold gammaOf
  norm_num

/-- The concrete Landau–Zener exponent `2π` is positive. -/
theorem witness_gammaOf_pos : 0 < gammaOf (1 : ℝ) 1 1 := by
  rw [witness_gammaOf_value]
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- At time `t = 0`, Poisson thinning returns the initial survival `1`. -/
theorem witness_poissonNoPassage_zero :
    poissonNoPassage 2 (Real.log 2) 0 = 1 := by
  rw [poissonNoPassage_eq_survivalTime (nu := 2) (t := 0) log_two_pos,
    survivalTime_zero]

/-- The time integral of the survival function at `γ = log 2`, `ν = 2` equals
the mean first-passage time `1`. -/
theorem witness_survivalTime_integral :
    ∫ t in Set.Ioi (0 : ℝ), survivalTime 2 (Real.log 2) t = 1 := by
  rw [survivalTime_integral_eq_meanFirstPassageTime (nu := 2) (gamma := Real.log 2)
      (by norm_num) log_two_pos, meanFirstPassageTime_two_log_two]

end

end AIEDYN

