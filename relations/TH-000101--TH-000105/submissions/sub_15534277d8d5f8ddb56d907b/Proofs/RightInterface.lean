/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000105
  version: 3
  submission_id: sub_9d16a408803a4114b493b4fb
  repo_commit: fd3313615236b96457669cad4da281666aa106ab
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Analytic.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
Fano discrete–continuum interference lineshape (TH-000105).

Definitions of the standard single-resonance Fano model: the
continuum-normalized profile `F_q(ε) = D^2 (q + ε)^2 / (1 + ε^2)`, the reduced
energy `ε = 2 (E - E_r) / Γ`, the energy-axis lineshape, and the convention
record used for the kernel `QuantityConvention` interface.

Analytic content lives in `Statements.lean`; the bundled form of the theory
card statement is proved in `Proofs.lean` and re-exported by `Theory.lean`.
-/

namespace FANO

open ChemLean.Kernel

/-- Convention attached to the continuum-normalized Fano profile:
symbol `F_q(ε)`, dimensionless (continuum-normalized) unit, reference value
`D^2` approached as `|ε| → ∞`. -/
def fanoConvention : QuantityConvention :=
  { symbol := "F_q(ε)"
    unit := "1 (continuum-normalized)"
    reference := "continuum intensity D^2 at |ε| → ∞" }

noncomputable section

/-- The continuum-normalized single-resonance Fano profile
`F_q(ε) = D^2 (q + ε)^2 / (1 + ε^2)`.

`D` is the pathway-dependent scale, `q` the real asymmetry parameter and `ε`
the reduced energy. -/
def profile (D q ε : ℝ) : ℝ := D ^ 2 * (q + ε) ^ 2 / (1 + ε ^ 2)

/-- Reduced energy `ε = 2 (E - E_r) / Γ` of the standard Fano model.
`E_r` is the discrete resonance energy and `Γ > 0` the resonance width. -/
def reducedEnergy (Γ E_r E : ℝ) : ℝ := 2 * (E - E_r) / Γ

/-- The Fano profile as a function of the physical energy `E`,
i.e. `F_q(ε(E))` with `ε(E) = 2 (E - E_r) / Γ`. -/
def lineShape (D q Γ E_r : ℝ) (E : ℝ) : ℝ := profile D q (reducedEnergy Γ E_r E)

end

/-- The denominator `1 + ε^2` of the profile is strictly positive. -/
theorem one_add_sq_pos (ε : ℝ) : 0 < 1 + ε ^ 2 := by
  positivity

/-- The profile is nonnegative for every real scale, asymmetry and reduced energy. -/
theorem profile_nonneg (D q ε : ℝ) : 0 ≤ profile D q ε := by
  unfold profile
  positivity

/-- For a nonzero scale the profile vanishes exactly at the destructive-interference
point `ε = -q`. -/
theorem profile_eq_zero_iff (D q ε : ℝ) (hD : D ≠ 0) :
    profile D q ε = 0 ↔ ε = -q := by
  unfold profile
  have hden : (1 + ε ^ 2) ≠ 0 := ne_of_gt (one_add_sq_pos ε)
  rw [div_eq_zero_iff]
  constructor
  · rintro (hnum | hden0)
    · have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
      have hsum : q + ε = 0 := by
        have hsq : (q + ε) ^ 2 = 0 := by
          rcases mul_eq_zero.mp hnum with h | h
          · exact absurd h hD2
          · exact h
        exact sq_eq_zero_iff.mp hsq
      linarith
    · exact absurd hden0 hden
  · intro h
    subst h
    simp

end FANO

/-
Fano lineshape (TH-000105): individual statements about the ideal isolated
profile.

Each theorem isolates one clause of the theory card: the destructive-interference
zero, the two limits `ε → ±∞`, the global bound, the finite maximum at `1/q` with
its uniqueness, and the symmetric antiresonance at `q = 0`. The energy-axis
counterparts translate `ε` back through `ε = 2 (E - E_r) / Γ`.
-/

namespace FANO

open Filter Topology

/-- Destructive interference: the profile vanishes at `ε = -q`. -/
theorem profile_zero (D q : ℝ) : profile D q (-q) = 0 := by
  unfold profile
  have h : q + -q = 0 := by ring
  rw [h]
  simp

/-- The profile approaches the continuum value `D^2` as `ε → +∞`. -/
theorem profile_tendsto_atTop (D q : ℝ) :
    Tendsto (fun ε : ℝ => profile D q ε) atTop (𝓝 (D ^ 2)) := by
  have hG : Tendsto (fun u : ℝ => D ^ 2 * (q * u + 1) ^ 2 / (u ^ 2 + 1))
      (𝓝 0) (𝓝 (D ^ 2)) := by
    have hc : ContinuousAt (fun u : ℝ => D ^ 2 * (q * u + 1) ^ 2 / (u ^ 2 + 1)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  have hinv : Tendsto (fun ε : ℝ => (1 : ℝ) / ε) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hcomp : Tendsto (fun ε : ℝ => D ^ 2 * (q * (1 / ε) + 1) ^ 2 / ((1 / ε) ^ 2 + 1))
      atTop (𝓝 (D ^ 2)) := hG.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with ε hε
  unfold profile
  field_simp

/-- The profile approaches the continuum value `D^2` as `ε → -∞`. -/
theorem profile_tendsto_atBot (D q : ℝ) :
    Tendsto (fun ε : ℝ => profile D q ε) atBot (𝓝 (D ^ 2)) := by
  have hG : Tendsto (fun u : ℝ => D ^ 2 * (q * u + 1) ^ 2 / (u ^ 2 + 1))
      (𝓝 0) (𝓝 (D ^ 2)) := by
    have hc : ContinuousAt (fun u : ℝ => D ^ 2 * (q * u + 1) ^ 2 / (u ^ 2 + 1)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  have hinv : Tendsto (fun ε : ℝ => (1 : ℝ) / ε) atBot (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atBot_zero (𝕜 := ℝ))
  have hcomp : Tendsto (fun ε : ℝ => D ^ 2 * (q * (1 / ε) + 1) ^ 2 / ((1 / ε) ^ 2 + 1))
      atBot (𝓝 (D ^ 2)) := hG.comp hinv
  refine hcomp.congr' ?_
  filter_upwards [eventually_ne_atBot (0 : ℝ)] with ε hε
  unfold profile
  field_simp

/-- Global bound: for a nonnegative scale the profile never exceeds `D^2 (1 + q^2)`. -/
theorem profile_le_max (D q ε : ℝ) (hD : 0 ≤ D) :
    profile D q ε ≤ D ^ 2 * (1 + q ^ 2) := by
  have hden : 0 < 1 + ε ^ 2 := one_add_sq_pos ε
  have hsq : (q + ε) ^ 2 ≤ (1 + q ^ 2) * (1 + ε ^ 2) := by
    nlinarith [sq_nonneg (1 - q * ε)]
  rw [profile, div_le_iff₀ hden]
  calc D ^ 2 * (q + ε) ^ 2
      ≤ D ^ 2 * ((1 + q ^ 2) * (1 + ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg D)
    _ = D ^ 2 * (1 + q ^ 2) * (1 + ε ^ 2) := by ring

/-- The asymmetric maximum: for `q ≠ 0` the profile attains the value
`D^2 (1 + q^2)` at `ε = 1/q`. -/
theorem profile_at_inv (D q : ℝ) (hq : q ≠ 0) :
    profile D q (1 / q) = D ^ 2 * (1 + q ^ 2) := by
  unfold profile
  have hden : (1 + (1 / q) ^ 2) ≠ 0 := ne_of_gt (one_add_sq_pos (1 / q))
  rw [div_eq_iff hden]
  field_simp
  ring

/-- For a positive scale and `q ≠ 0`, the value `D^2 (1 + q^2)` is attained only at
`ε = 1/q`: the maximum position is unique. -/
theorem profile_eq_max_iff (D q ε : ℝ) (hD : 0 < D) (hq : q ≠ 0) :
    profile D q ε = D ^ 2 * (1 + q ^ 2) ↔ ε = 1 / q := by
  constructor
  · intro h
    have hden : (1 + ε ^ 2) ≠ 0 := ne_of_gt (one_add_sq_pos ε)
    have hleft : profile D q ε * (1 + ε ^ 2) = D ^ 2 * (q + ε) ^ 2 := by
      unfold profile
      exact div_mul_cancel₀ _ hden
    have hmul : D ^ 2 * (q + ε) ^ 2 = D ^ 2 * (1 + q ^ 2) * (1 + ε ^ 2) := by
      rw [← hleft, h]
    have hDne : D ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hsq : (q + ε) ^ 2 = (1 + q ^ 2) * (1 + ε ^ 2) := by
      refine mul_left_cancel₀ hDne ?_
      rw [hmul]
      ring
    have hident : (1 + q ^ 2) * (1 + ε ^ 2) - (q + ε) ^ 2 = (1 - q * ε) ^ 2 := by
      ring
    have hzero : (1 - q * ε) ^ 2 = 0 := by linarith
    have hlin : 1 - q * ε = 0 := sq_eq_zero_iff.mp hzero
    have hone : ε * q = 1 := by linarith
    rw [eq_div_iff hq]
    exact hone
  · intro h
    rw [h]
    exact profile_at_inv D q hq

/-- Every non-maximal reduced energy gives a strictly smaller value: the maximum at
`ε = 1/q` is strict. -/
theorem profile_lt_max_of_ne (D q ε : ℝ) (hD : 0 < D) (hq : q ≠ 0) (h : ε ≠ 1 / q) :
    profile D q ε < D ^ 2 * (1 + q ^ 2) := by
  refine lt_of_le_of_ne (profile_le_max D q ε (le_of_lt hD)) ?_
  intro hcontra
  exact h ((profile_eq_max_iff D q ε hD hq).mp hcontra)

/-- The `q = 0` limit reduces to the symmetric antiresonance
`D^2 ε^2 / (1 + ε^2)`. -/
theorem profile_q_zero (D : ℝ) (ε : ℝ) :
    profile D 0 ε = D ^ 2 * ε ^ 2 / (1 + ε ^ 2) := by
  unfold profile
  ring_nf

/-- The `q = 0` antiresonance is symmetric: `F_0(-ε) = F_0(ε)`. -/
theorem profile_q_zero_even (D : ℝ) (ε : ℝ) :
    profile D 0 (-ε) = profile D 0 ε := by
  unfold profile
  ring_nf

/-- At `q = 0` the profile vanishes at `ε = 0` (the antiresonance dip). -/
theorem profile_q_zero_zero (D : ℝ) : profile D 0 0 = 0 := by
  unfold profile
  simp

/-- Energy-axis form of the zero: `ε = -q` corresponds to `E = E_r - q Γ / 2`. -/
theorem reducedEnergy_eq_neg_iff (Γ E_r q E : ℝ) (hΓ : Γ ≠ 0) :
    reducedEnergy Γ E_r E = -q ↔ E = E_r - q * Γ / 2 := by
  unfold reducedEnergy
  rw [div_eq_iff hΓ]
  constructor <;> intro h <;> linarith

/-- The physical energy at which the lineshape vanishes is `E_r - q Γ / 2`. -/
theorem lineShape_zero_iff (D q Γ E_r E : ℝ) (hD : D ≠ 0) (hΓ : Γ ≠ 0) :
    lineShape D q Γ E_r E = 0 ↔ E = E_r - q * Γ / 2 := by
  unfold lineShape
  rw [profile_eq_zero_iff D q (reducedEnergy Γ E_r E) hD]
  exact reducedEnergy_eq_neg_iff Γ E_r q E hΓ

/-- Energy-axis form of the maximum: for `q ≠ 0` the profile attains `D^2 (1 + q^2)`
at `E = E_r + Γ / (2 q)` and nowhere exceeds it. -/
theorem lineShape_max_at (D q Γ E_r : ℝ) (hD : 0 ≤ D) (hq : q ≠ 0) (hΓ : Γ ≠ 0) :
    lineShape D q Γ E_r (E_r + Γ / (2 * q)) = D ^ 2 * (1 + q ^ 2) ∧
      ∀ E : ℝ, lineShape D q Γ E_r E ≤ D ^ 2 * (1 + q ^ 2) := by
  constructor
  · have hred : reducedEnergy Γ E_r (E_r + Γ / (2 * q)) = 1 / q := by
      unfold reducedEnergy
      field_simp
      ring
    unfold lineShape
    rw [hred]
    exact profile_at_inv D q hq
  · intro E
    exact profile_le_max D q (reducedEnergy Γ E_r E) hD

end FANO

/-
Fano lineshape (TH-000105): assembled results.

`fano_ideal_profile` bundles every clause of the theory card for the ideal
isolated single-resonance profile, and `fano_ideal_profile_energy` restates the
zero and the maximum on the physical energy axis. The `nontrivial_*` lemmas are
concrete numerical checks showing that the statements are not vacuous and that
the bound is attained strictly only at `ε = 1/q`.
-/

namespace FANO

open Filter Topology

/-- Bundled statement of the ideal isolated Fano profile with positive scale `D`:
the profile vanishes at `ε = -q`, tends to `D^2` at `ε → ±∞`, is nonnegative,
is bounded by `D^2 (1 + q^2)`, attains that bound at `ε = 1/q` when `q ≠ 0` and
only there, and degenerates to the symmetric antiresonance for `q = 0`. -/
theorem fano_ideal_profile (D q : ℝ) (hD : 0 < D) :
    profile D q (-q) = 0 ∧
      Tendsto (fun ε : ℝ => profile D q ε) atTop (𝓝 (D ^ 2)) ∧
      Tendsto (fun ε : ℝ => profile D q ε) atBot (𝓝 (D ^ 2)) ∧
      (∀ ε : ℝ, 0 ≤ profile D q ε) ∧
      (∀ ε : ℝ, profile D q ε ≤ D ^ 2 * (1 + q ^ 2)) ∧
      (q ≠ 0 → profile D q (1 / q) = D ^ 2 * (1 + q ^ 2)) ∧
      (q ≠ 0 → ∀ ε : ℝ, profile D q ε = D ^ 2 * (1 + q ^ 2) → ε = 1 / q) ∧
      (q = 0 → ∀ ε : ℝ, profile D 0 ε = D ^ 2 * ε ^ 2 / (1 + ε ^ 2)) ∧
      (q = 0 → ∀ ε : ℝ, profile D 0 (-ε) = profile D 0 ε) := by
  refine ⟨profile_zero D q, profile_tendsto_atTop D q, profile_tendsto_atBot D q,
    fun ε => profile_nonneg D q ε, fun ε => profile_le_max D q ε (le_of_lt hD),
    ?_, ?_, ?_, ?_⟩
  · intro hq
    exact profile_at_inv D q hq
  · intro hq ε h
    exact (profile_eq_max_iff D q ε hD hq).mp h
  · intro _ ε
    exact profile_q_zero D ε
  · intro _ ε
    exact profile_q_zero_even D ε

/-- Energy-axis version of the Fano statement for `Γ > 0`: the lineshape vanishes
at `E = E_r - q Γ / 2`, never exceeds `D^2 (1 + q^2)`, and for `q ≠ 0` attains
that value at `E = E_r + Γ / (2 q)`. -/
theorem fano_ideal_profile_energy (D q Γ E_r : ℝ) (hD : 0 < D) (hΓ : 0 < Γ) :
    lineShape D q Γ E_r (E_r - q * Γ / 2) = 0 ∧
      (∀ E : ℝ, lineShape D q Γ E_r E ≤ D ^ 2 * (1 + q ^ 2)) ∧
      (q ≠ 0 → lineShape D q Γ E_r (E_r + Γ / (2 * q)) = D ^ 2 * (1 + q ^ 2)) := by
  have hΓne : Γ ≠ 0 := ne_of_gt hΓ
  refine ⟨?_, ?_, ?_⟩
  · have hred : reducedEnergy Γ E_r (E_r - q * Γ / 2) = -q := by
      unfold reducedEnergy
      field_simp
      ring
    unfold lineShape
    rw [hred]
    exact profile_zero D q
  · intro E
    exact profile_le_max D q (reducedEnergy Γ E_r E) (le_of_lt hD)
  · intro hq
    exact (lineShape_max_at D q Γ E_r (le_of_lt hD) hq hΓne).1

/-- Concrete check: with `D = 2`, `q = 3` the profile vanishes at `ε = -3`. -/
theorem nontrivial_zero_value : profile 2 3 (-3) = 0 := by
  unfold profile
  norm_num

/-- Concrete check: with `D = 1`, `q = 2` the maximum value `5` is attained at `ε = 1/2`. -/
theorem nontrivial_max_value : profile 1 2 (1 / 2) = 5 := by
  unfold profile
  norm_num

/-- Concrete check: the bound is strict away from `ε = 1/q`; at `ε = 0` the value is `4 < 5`. -/
theorem nontrivial_strict_below : profile 1 2 0 = 4 ∧ profile 1 2 0 < 1 ^ 2 * (1 + 2 ^ 2) := by
  constructor <;> norm_num [profile]

/-- Concrete check: the profile is not identically zero. -/
theorem nontrivial_not_identically_zero : ∃ ε : ℝ, profile 1 2 ε ≠ 0 :=
  ⟨0, by norm_num [profile]⟩

/-- Concrete check: the asymptotic value `D^2 = 1` differs from the value at `ε = 0`,
so the limit clause is a genuine asymptotic statement. -/
theorem nontrivial_limit_value : profile 1 2 0 = 4 ∧ profile 1 2 0 ≠ (1 : ℝ) ^ 2 := by
  constructor <;> norm_num [profile]

/-- Concrete check: at `q = 0` the profile takes the antiresonance value `4/5`. -/
theorem nontrivial_antiresonance : profile 1 0 2 = 4 / 5 := by
  norm_num [profile]

/-- Concrete check: on the energy axis with `D = 2`, `q = 3`, `Γ = 4`, `E_r = 1` the
lineshape vanishes at `E = E_r - q Γ / 2 = -5`. -/
theorem nontrivial_lineShape_zero : lineShape 2 3 4 1 (1 - 3 * 4 / 2) = 0 := by
  unfold lineShape reducedEnergy profile
  norm_num

end FANO

/-
Entry module for TH-000105, "Fano Discrete–Continuum Interference Lineshape"
(Fano 离散态–连续谱干涉线型).

Layers:
* `Definitions` — profile `F_q(ε) = D^2 (q + ε)^2 / (1 + ε^2)`, reduced energy
  `ε = 2 (E - E_r) / Γ`, energy-axis lineshape, convention record, and the
  elementary facts (denominator positivity, nonnegativity, zero set).
* `Statements` — one theorem per clause of the theory card: the destructive
  interference zero, both limits `ε → ±∞`, the global bound, the finite maximum
  at `ε = 1/q` and its uniqueness, the `q = 0` symmetric antiresonance, and the
  energy-axis counterparts.
* `Proofs` — the bundled theorem `FANO.fano_ideal_profile` (and its energy-axis
  form) together with concrete numerical non-triviality checks.

The model is the standard single-discrete-state / single-continuum interference
model; overlapping resonances, multiple continua and non-trivial backgrounds are
explicitly outside the scope of these statements.
-/
