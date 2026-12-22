import ChemLean.Kernel.Kinetics
import ChemLean.Kernel.Units
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000237
  version: 1
  submission_id: sub_5fee3359ef1b948fdd7f63eb
  repo_commit: a6cde53a83da127190f56714dba6c713ec146b21
  Source modules merged: Definitions.lean, Statements.lean, Proofs/Witness.lean
-/

/- ===== from Definitions.lean ===== -/

/-!
# Twisted intramolecular charge transfer in a constrained two-state network:
definitions (TH-000237)

This file fixes the agent-specified model used in the theory card.  `Q` is an
abstract torsional configuration type; `step` is an explicit elementary
torsional move; `D_agg` and `D_sol` are accessible torsional domains with
`D_agg ⊆ D_sol`; and `Θ` is the CT-forming region.  A torsional path inside a
domain is a reflexive-transitive chain of `step` moves whose vertices all lie
in that domain.  The CT rate has the finite-barrier form
`k_CT(D) = A * exp(-G(D) / (R * T))`, built by reusing the shared kernel
`ChemLean.Kernel.ArrheniusInterface`.  The LE-state emission yield is
`Y_LE = k_r / (k_r + k_nr + k_CT)`.

Units convention: rates are in inverse seconds (`s⁻¹`), barriers are molar
activation free energies (`J/mol`), `R` is the molar gas constant used by the
kernel `PhysicalConstants` record, and temperature is in kelvin.  The torsional
coordinate and the torsional configuration type carry no units.  Population
yields are dimensionless.  No thermodynamic standard state is used.
-/

namespace TICT

open ChemLean.Kernel

noncomputable section

/-- Two accessible torsional domains with the card's inclusion
`D_agg ⊆ D_sol`. -/
structure AccessibleDomains (Q : Type*) where
  D_agg : Set Q
  D_sol : Set Q
  subset : D_agg ⊆ D_sol

/-- A torsional path inside a domain: the starting configuration lies in `D`
and the path is a reflexive-transitive chain of elementary torsional moves,
every vertex of which lies in `D`.  The endpoint membership is proved as
`pathWithin_end_mem`, not assumed by the definition. -/
def PathWithin {Q : Type*} (step : Q → Q → Prop) (D : Set Q) (q q' : Q) : Prop :=
  q ∈ D ∧ Relation.ReflTransGen (fun a b => step a b ∧ a ∈ D ∧ b ∈ D) q q'

/-- Reachability of the CT-forming region from `q` by a torsional path inside
`D`. -/
def ReachesCT {Q : Type*} (step : Q → Q → Prop) (Θ : Set Q) (D : Set Q) (q : Q) : Prop :=
  ∃ θ, θ ∈ Θ ∧ PathWithin step D q θ

/-- No torsional path inside `D` reaches the CT-forming region. -/
def NoCTPath {Q : Type*} (step : Q → Q → Prop) (Θ : Set Q) (D : Set Q) : Prop :=
  ∀ q, ¬ ReachesCT step Θ D q

/-- The shared kernel Arrhenius interface for a specified barrier height `G`.
The pre-exponential factor `A` and all physical constants (including `R`) are
shared; only the barrier height varies with the torsional domain. -/
def barrierInterface (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (G : ℝ) :
    ArrheniusInterface where
  constants := C
  A := A
  A_pos := hA
  Ea := G

/-- The finite-barrier rate `k(G) = A * exp(-G / (R * T))`, built from the
shared kernel `ArrheniusInterface.rateConstant`. -/
def kFromBarrier (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T G : ℝ) : ℝ :=
  (barrierInterface C A hA G).rateConstant T

/-- Domain-dependent CT rate `k_CT(D) = k(G(D))`, where `G : Set Q → ℝ`
assigns the activation free energy `G‡(D)` to each accessible domain. -/
def kCT {Q : Type*} (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T : ℝ)
    (G : Set Q → ℝ) (D : Set Q) : ℝ :=
  kFromBarrier C A hA T (G D)

/-- The LE-state emission yield `Y_LE = k_r / (k_r + k_nr + k_CT)`. -/
def emissionYield (k_r k_nr k_CT : ℝ) : ℝ :=
  k_r / (k_r + k_nr + k_CT)

/-- Units and reference convention for the constrained two-state network,
reusing the shared kernel `ChemLean.Kernel.Units.QuantityConvention`. -/
def networkConvention : QuantityConvention where
  symbol := "Q, D_agg, D_sol, Θ, q; A, R, T_temp, G‡; k_r, k_nr, k_CT"
  unit := "rates s⁻¹; barriers J/mol; temperature K; torsional configuration unitless"
  reference := "agent-specified constrained LE–CT torsional network"

end

end TICT

/- ===== from Statements.lean ===== -/

/-!
# Twisted intramolecular charge transfer in a constrained two-state network:
statements and proofs (TH-000237)

The main conditional predictions of the theory card are formalized:

* if `D_agg ∩ Θ = ∅`, no torsional path inside `D_agg` reaches `Θ`;
* every torsional path inside `D_agg` is also a path inside `D_sol`, because
  `D_agg ⊆ D_sol`;
* a larger barrier `G(D_agg) > G(D_sol)` implies a smaller CT rate
  `k_CT(D_agg) < k_CT(D_sol)` in the finite-barrier model;
* for positive `k_r`, nonnegative `k_nr`, and positive `k_CT`, the yield
  `Y_LE = k_r / (k_r + k_nr + k_CT)` is strictly decreasing in `k_CT`, so the
  barrier-induced decrease of `k_CT` strictly increases `Y_LE`.

The main theorem `TICT.main_predictions` collects the path-exclusion, rate,
and yield claims; reachability monotonicity is an auxiliary result.  The
caveats of the card (emissive `CT*` and reverse transfer) are recorded as
scope limitations in the report; no unconditional claim is made about them.
-/

namespace TICT

open ChemLean.Kernel

variable {Q : Type*}

noncomputable section

/-! ## Torsional paths and reachability -/

/-- Unpacking lemma for the accessible-domain record: the structure field
`subset` is exported as the theorem `TICT.AccessibleDomains.inclusion`. -/
theorem AccessibleDomains.inclusion (Dom : AccessibleDomains Q) :
    Dom.D_agg ⊆ Dom.D_sol :=
  Dom.subset

/-- The endpoint of a torsional path inside `D` lies in `D`.  This is proved
by induction on the reflexive-transitive closure, so reachability of `Θ` is
genuinely incompatible with `D ∩ Θ = ∅`. -/
theorem pathWithin_end_mem {step : Q → Q → Prop} {D : Set Q} {q q' : Q}
    (hp : PathWithin step D q q') : q' ∈ D := by
  rcases hp with ⟨hq, hp⟩
  induction hp with
  | refl => exact hq
  | tail _ hstep _ => exact hstep.2.2

/-- A path inside a smaller domain is a path inside every larger domain. -/
theorem pathWithin_mono {step : Q → Q → Prop} {D₁ D₂ : Set Q} (hsub : D₁ ⊆ D₂)
    {q q' : Q} (hp : PathWithin step D₁ q q') : PathWithin step D₂ q q' := by
  rcases hp with ⟨hq, hp⟩
  refine ⟨hsub hq, ?_⟩
  have hr : (fun a b => step a b ∧ a ∈ D₁ ∧ b ∈ D₁) ≤
      (fun a b => step a b ∧ a ∈ D₂ ∧ b ∈ D₂) := by
    intro a b h
    exact ⟨h.1, hsub h.2.1, hsub h.2.2⟩
  exact Relation.ReflTransGen.mono hr q q' hp

/-- Reachability of the CT-forming region is monotone in the accessible
domain. -/
theorem reachesCT_mono {step : Q → Q → Prop} {Θ D₁ D₂ : Set Q} (hsub : D₁ ⊆ D₂)
    {q : Q} (h : ReachesCT step Θ D₁ q) : ReachesCT step Θ D₂ q := by
  rcases h with ⟨θ, hθ, hp⟩
  exact ⟨θ, hθ, pathWithin_mono hsub hp⟩

/-- If `D` and `Θ` are disjoint, no torsional path inside `D` reaches the
CT-forming region `Θ`. -/
theorem no_reachesCT_of_disjoint {step : Q → Q → Prop} {Θ D : Set Q}
    (hdisj : D ∩ Θ = ∅) (q : Q) : ¬ ReachesCT step Θ D q := by
  rintro ⟨θ, hθ, hp⟩
  have hmem : θ ∈ D ∩ Θ := ⟨pathWithin_end_mem hp, hθ⟩
  rw [hdisj] at hmem
  exact hmem

/-- The card's path-exclusion statement: `D_agg ∩ Θ = ∅` excludes every
torsional path inside `D_agg` from reaching `Θ`. -/
theorem no_path_to_CT {step : Q → Q → Prop} {Θ D : Set Q}
    (hdisj : D ∩ Θ = ∅) : NoCTPath step Θ D := by
  intro q
  exact no_reachesCT_of_disjoint hdisj q

/-- For the card's accessible domains `D_agg ⊆ D_sol`, any path that reaches
`Θ` inside `D_agg` also reaches `Θ` inside `D_sol`. -/
theorem reachesCT_mono_of_accessible (Dom : AccessibleDomains Q)
    (step : Q → Q → Prop) (Θ : Set Q) {q : Q}
    (h : ReachesCT step Θ Dom.D_agg q) : ReachesCT step Θ Dom.D_sol q :=
  reachesCT_mono Dom.subset h

/-! ## Finite-barrier CT rates -/

/-- The rate from a barrier height is positive for positive `A`, reusing
`ArrheniusInterface.rateConstant_pos` from the shared kernel. -/
theorem kFromBarrier_pos (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T G : ℝ) :
    0 < kFromBarrier C A hA T G :=
  ArrheniusInterface.rateConstant_pos (barrierInterface C A hA G) T

/-- The domain-dependent CT rate is positive. -/
theorem kCT_pos (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T : ℝ)
    (G : Set Q → ℝ) (D : Set Q) : 0 < kCT C A hA T G D :=
  kFromBarrier_pos C A hA T (G D)

/-- A strictly larger barrier gives a strictly smaller rate when `A > 0`,
`R > 0`, and `T > 0` are shared.  This is the exponential comparison in the
finite-barrier model. -/
theorem kFromBarrier_lt_of_barrier_gt (C : PhysicalConstants) {A T G₁ G₂ : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hG : G₁ < G₂) :
    kFromBarrier C A hA T G₂ < kFromBarrier C A hA T G₁ := by
  unfold kFromBarrier barrierInterface ArrheniusInterface.rateConstant
  have hRT : 0 < C.R * T := mul_pos C.R_pos hT
  have hdiv : G₁ / (C.R * T) < G₂ / (C.R * T) :=
    div_lt_div_of_pos_right hG hRT
  have hneg : -(G₂ / (C.R * T)) < -(G₁ / (C.R * T)) := by linarith
  have hexp : Real.exp (-(G₂ / (C.R * T))) < Real.exp (-(G₁ / (C.R * T))) :=
    Real.exp_lt_exp.mpr hneg
  exact mul_lt_mul_of_pos_left hexp hA

/-- Domain-level form: `G(D_sol) < G(D_agg)` implies
`k_CT(D_agg) < k_CT(D_sol)`. -/
theorem kCT_lt_of_barrier_gt (C : PhysicalConstants) {A T : ℝ} (hA : 0 < A)
    (hT : 0 < T) (G : Set Q → ℝ) {D₁ D₂ : Set Q} (hG : G D₁ < G D₂) :
    kCT C A hA T G D₂ < kCT C A hA T G D₁ :=
  kFromBarrier_lt_of_barrier_gt C hA hT hG

/-! ## LE emission yield -/

/-- The LE emission yield is positive under the card's bounds. -/
theorem emissionYield_pos {k_r k_nr k_CT : ℝ} (hkr : 0 < k_r)
    (hnr : 0 ≤ k_nr) (hk : 0 < k_CT) : 0 < emissionYield k_r k_nr k_CT := by
  unfold emissionYield
  exact div_pos hkr (by linarith)

/-- The LE emission yield is strictly below one when `k_CT > 0`. -/
theorem emissionYield_lt_one {k_r k_nr k_CT : ℝ} (hkr : 0 < k_r)
    (hnr : 0 ≤ k_nr) (hk : 0 < k_CT) : emissionYield k_r k_nr k_CT < 1 := by
  unfold emissionYield
  rw [div_lt_one (by linarith)]
  linarith

/-- For fixed `k_r > 0` and `k_nr ≥ 0`, the yield
`Y_LE = k_r / (k_r + k_nr + k_CT)` is strictly decreasing in `k_CT`. -/
theorem emissionYield_strictAnti {k_r k_nr k₁ k₂ : ℝ} (hkr : 0 < k_r)
    (hnr : 0 ≤ k_nr) (hk₁ : 0 < k₁) (h : k₁ < k₂) :
    emissionYield k_r k_nr k₂ < emissionYield k_r k_nr k₁ := by
  unfold emissionYield
  have hd₁ : 0 < k_r + k_nr + k₁ := by linarith
  have hden : k_r + k_nr + k₁ < k_r + k_nr + k₂ := by linarith
  have hrecip : 1 / (k_r + k_nr + k₂) < 1 / (k_r + k_nr + k₁) :=
    one_div_lt_one_div_of_lt hd₁ hden
  have hmul := mul_lt_mul_of_pos_left hrecip hkr
  simpa [one_div, div_eq_mul_inv] using hmul

/-- The card's emission-enhancement prediction: with shared positive `A`,
`R`, `T`, positive `k_r`, and nonnegative `k_nr`, a larger aggregation barrier
`G(D_sol) < G(D_agg)` yields a larger LE emission yield in `D_agg`. -/
theorem emissionYield_agg_gt_sol (C : PhysicalConstants) {A k_r k_nr T : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hkr : 0 < k_r) (hnr : 0 ≤ k_nr)
    (G : Set Q → ℝ) (D_agg D_sol : Set Q) (hG : G D_sol < G D_agg) :
    emissionYield k_r k_nr (kCT C A hA T G D_sol) <
      emissionYield k_r k_nr (kCT C A hA T G D_agg) := by
  have hk : kCT C A hA T G D_agg < kCT C A hA T G D_sol :=
    kCT_lt_of_barrier_gt C hA hT G hG
  have hkagg : 0 < kCT C A hA T G D_agg := kCT_pos C A hA T G D_agg
  exact emissionYield_strictAnti hkr hnr hkagg hk

/-! ## Main conditional predictions -/

/-- The constrained two-state network's main conditional predictions: under
the card's accessible-domain setting, path exclusion, shared positive
Arrhenius parameters, dark and irreversibly formed CT state, and a strictly
higher aggregation barrier, (i) no path inside `D_agg` reaches `Θ`,
(ii) the CT rate is smaller in `D_agg`, and (iii) the LE emission yield is
larger in `D_agg`. -/
theorem main_predictions (Dom : AccessibleDomains Q) (step : Q → Q → Prop)
    (Θ : Set Q) (hdisj : Dom.D_agg ∩ Θ = ∅)
    (C : PhysicalConstants) {A k_r k_nr T : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hkr : 0 < k_r) (hnr : 0 ≤ k_nr)
    (G : Set Q → ℝ) (hG : G Dom.D_sol < G Dom.D_agg) :
    NoCTPath step Θ Dom.D_agg ∧
      kCT C A hA T G Dom.D_agg < kCT C A hA T G Dom.D_sol ∧
      emissionYield k_r k_nr (kCT C A hA T G Dom.D_sol) <
        emissionYield k_r k_nr (kCT C A hA T G Dom.D_agg) := by
  refine ⟨?_, ?_, ?_⟩
  · exact no_path_to_CT hdisj
  · exact kCT_lt_of_barrier_gt C hA hT G hG
  · exact emissionYield_agg_gt_sol C hA hT hkr hnr G Dom.D_agg Dom.D_sol hG

end

end TICT

/- ===== from Proofs/Witness.lean ===== -/

/-!
# Concrete witnesses and nontriviality checks (TH-000237)

The witnesses instantiate the card's assumptions with a two-point torsional
configuration space and concrete positive model parameters.  The point `1` is
the CT-forming configuration, `D_sol = {0,1}` contains a path to it, while
`D_agg = {0}` is disjoint from `Θ = {1}`.  Numeric barrier heights produce a
strictly smaller CT rate in `D_agg`, and rational rates produce a strict
difference in the LE emission yield.  These checks show that the hypotheses
are jointly satisfiable and that the conclusions are not vacuous.
-/

namespace TICT

open ChemLean.Kernel

noncomputable section

/-! ## Torsional-path witnesses -/

/-- The two-point torsional step relation: the only step is `0 → 1`. -/
def witnessStep (a b : Fin 2) : Prop := a = 0 ∧ b = 1

/-- The CT-forming region consists of the configuration `1`. -/
def witnessTheta : Set (Fin 2) := {1}

/-- The aggregation domain consists of the configuration `0`. -/
def witnessDagg : Set (Fin 2) := {0}

/-- The solution domain contains both configurations. -/
def witnessDsol : Set (Fin 2) := {0, 1}

/-- The accessible-domain record `{0} ⊆ {0,1}`. -/
def witnessDomains : AccessibleDomains (Fin 2) where
  D_agg := witnessDagg
  D_sol := witnessDsol
  subset := by
    intro x hx
    simp [witnessDagg, witnessDsol] at hx ⊢
    exact Or.inl hx

/-- `D_agg` and `Θ` are disjoint in the witness network. -/
theorem witness_disjoint : witnessDagg ∩ witnessTheta = ∅ := by
  ext x
  simp [witnessDagg, witnessTheta]

/-- The witness network satisfies the card's path-exclusion hypothesis. -/
theorem witness_no_path_agg :
    ¬ ReachesCT witnessStep witnessTheta witnessDagg (0 : Fin 2) :=
  no_reachesCT_of_disjoint witness_disjoint 0

/-- Nevertheless, the solution domain does contain a path to the CT region:
the step `0 → 1` stays inside `D_sol`.  Thus the reachability predicate is not
identically false and the aggregation restriction is meaningful. -/
theorem witness_path_sol :
    ReachesCT witnessStep witnessTheta witnessDsol (0 : Fin 2) := by
  refine ⟨1, by simp [witnessTheta], ?_⟩
  refine ⟨by simp [witnessDsol], ?_⟩
  exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl
    (by simp [witnessStep, witnessDsol])

/-- The path `0 → 1` is not a path inside `D_agg`. -/
theorem witness_no_reach_agg :
    ¬ ReachesCT witnessStep witnessTheta witnessDagg (0 : Fin 2) :=
  witness_no_path_agg

/-! ## Arrhenius and yield witnesses -/

/-- A concrete `PhysicalConstants` record with all constants equal to `1`.
This is a satisfiability witness, not a claim about physical CODATA values. -/
def witnessConstants : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- The shared pre-exponential factor `A = 1`. -/
def witnessA : ℝ := 1
theorem witnessA_pos : 0 < witnessA := by norm_num [witnessA]

/-- The shared temperature `T = 1`. -/
def witnessT : ℝ := 1
theorem witnessT_pos : 0 < witnessT := by norm_num [witnessT]

/-- A barrier function on the two-point configuration space: `G(D) = 0`
when the solution domain contains configuration `1`, and `G(D) = 1`
otherwise.  Thus `G(D_sol) = 0 < 1 = G(D_agg)`. -/
def witnessBarrier (D : Set (Fin 2)) : ℝ := by
  classical
  exact if (1 : Fin 2) ∈ D then 0 else 1

/-- The witness barrier gap `G(D_sol) < G(D_agg)`. -/
theorem witness_barrier_gap_domains :
    witnessBarrier witnessDomains.D_sol < witnessBarrier witnessDomains.D_agg := by
  classical
  simp [witnessBarrier, witnessDomains, witnessDagg, witnessDsol]

/-- With `A = R = T = 1`, the barrier `G = 1` gives rate `exp(-1)`. -/
theorem witness_k_agg :
    kFromBarrier witnessConstants witnessA witnessA_pos witnessT 1 = Real.exp (-1) := by
  simp [kFromBarrier, barrierInterface, ArrheniusInterface.rateConstant,
    witnessConstants, witnessA, witnessT]

/-- With `A = R = T = 1`, the barrier `G = 0` gives rate `1`. -/
theorem witness_k_sol :
    kFromBarrier witnessConstants witnessA witnessA_pos witnessT 0 = 1 := by
  simp [kFromBarrier, barrierInterface, ArrheniusInterface.rateConstant,
    witnessConstants, witnessA, witnessT]

/-- The strict-rate witness: barrier `1` gives a smaller rate than barrier `0`. -/
theorem witness_barrier_gap :
    kFromBarrier witnessConstants witnessA witnessA_pos witnessT 1 <
      kFromBarrier witnessConstants witnessA witnessA_pos witnessT 0 :=
  kFromBarrier_lt_of_barrier_gt witnessConstants witnessA_pos witnessT_pos
    (by norm_num : (0 : ℝ) < 1)

/-- The domain-level rate comparison on the witness barrier function. -/
theorem witness_rate_gap :
    kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
        witnessDomains.D_agg <
      kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
        witnessDomains.D_sol :=
  kCT_lt_of_barrier_gt witnessConstants witnessA_pos witnessT_pos witnessBarrier
    witness_barrier_gap_domains

/-- A purely rational yield witness: `k_CT = 1` gives `1/2`, while
`k_CT = 1/2` gives `2/3`. -/
theorem witness_yield_gap :
    emissionYield 1 0 1 < emissionYield 1 0 (1 / 2) := by
  norm_num [emissionYield]

/-- The card's main theorem instantiated at the witness network, showing all
path, rate, and yield hypotheses can hold simultaneously and produce strict
conclusions. -/
theorem witness_main_instance :
    NoCTPath witnessStep witnessTheta witnessDomains.D_agg ∧
      kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
          witnessDomains.D_agg <
        kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
          witnessDomains.D_sol ∧
      emissionYield 1 0
          (kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
            witnessDomains.D_sol) <
        emissionYield 1 0
          (kCT witnessConstants witnessA witnessA_pos witnessT witnessBarrier
            witnessDomains.D_agg) := by
  exact main_predictions witnessDomains witnessStep witnessTheta witness_disjoint
    witnessConstants witnessA_pos witnessT_pos (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 0) witnessBarrier witness_barrier_gap_domains

end

end TICT
