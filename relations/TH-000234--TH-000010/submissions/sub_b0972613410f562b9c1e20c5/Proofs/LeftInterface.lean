/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000234
  version: 1
  submission_id: sub_509bc9ecff0f51c5e3b42017
  repo_commit: da1434fbfa60a8479758ca44e4586e1731d3def4

  Source: accepted formalization of "Restriction of Intramolecular Motion by
  Accessible-Configuration Confinement" (RIMCONF).  Import lines and module
  dependencies are removed; the per-file `noncomputable section` blocks are
  closed explicitly after each original file, so the union compiles as one
  module.  Declaration names and signatures are unchanged.
-/

import ChemLean.Kernel.Units
import Mathlib.Order.ConditionallyCompleteLattice.WithTop
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section


/- ===== Definitions.lean ===== -/
/-
  Definitions for TH-000234 (RIMCONF): Restriction of Intramolecular Motion
  by Accessible-Configuration Confinement.

  Hard-confinement working model:
    Q nuclear-configuration space,
    F : Q → ℝ free-energy function,
    Dagg ⊆ Dsol ⊆ Q accessible domains,
    C ⊆ Q selected nonradiative funnel,
    FR ∈ ℝ common reactant reference with F(q) ≥ FR on Dsol,
    B(D) = inf_{q ∈ D ∩ C} (F(q) - FR), with B(D) = +∞ when D ∩ C = ∅,
    k(D) = A exp(-B(D)/(kB T)) for finite B(D), and 0 when B(D) = +∞.
-/

noncomputable section

open Classical

namespace RIMCONF

/-- Intramolecular coordinate class selected in the confinement model.
    Choosing torsional coordinates gives RIR; choosing vibrational coordinates
    gives RIV. -/
inductive MotionCoordinate where
  | torsional
  | vibrational
  deriving DecidableEq, Repr

namespace MotionCoordinate

/-- Standard acronym associated with each coordinate class:
    `torsional ↦ RIR`, `vibrational ↦ RIV`. -/
def acronym : MotionCoordinate → String
  | torsional => "RIR"
  | vibrational => "RIV"

end MotionCoordinate

/-- Activation barrier `B(D)` for a nonradiative funnel `C` over an accessible
    domain `D`, relative to the common reactant reference `FR`:
    `B(D) = inf_{q ∈ D ∩ C} (F(q) - FR)` when `D ∩ C` is nonempty, and
    `B(D) = +∞` when `D ∩ C = ∅`. The infimum is taken in `WithTop ℝ`, where
    `sInf ∅ = ⊤`, so the empty-intersection convention is built into the
    definition. -/
noncomputable def barrier {Q : Type*} (F : Q → ℝ) (FR : ℝ) (D C : Set Q) :
    WithTop ℝ :=
  sInf ((fun q => (F q - FR : WithTop ℝ)) '' (D ∩ C))

/-- Data and explicit assumptions of the hard-confinement working model.
    `Q` is the nuclear-configuration space, `coordinate` the selected
    intramolecular coordinate class, `F` the free-energy function, `FR` the
    common reactant reference, `Dsol` and `Dagg` the solution and aggregate
    accessible domains with `Dagg ⊆ Dsol`, and `C` the selected nonradiative
    funnel. `energy_ge_reference` records the stated assumption `F(q) ≥ FR`
    on the relevant accessible set `Dsol`. -/
structure ConfinementModel (Q : Type*) where
  coordinate : MotionCoordinate
  F : Q → ℝ
  FR : ℝ
  Dsol : Set Q
  Dagg : Set Q
  C : Set Q
  Dagg_subset_Dsol : Dagg ⊆ Dsol
  energy_ge_reference : ∀ q ∈ Dsol, FR ≤ F q

/-- Barrier `B(D)` of a model on a chosen accessible domain `D`. -/
noncomputable def domainBarrier {Q : Type*} (M : ConfinementModel Q) (D : Set Q) :
    WithTop ℝ :=
  barrier M.F M.FR D M.C

/-- Arrhenius-type rate constant associated with an extended barrier `B`:
    `k = A * exp(-B / (k_B * T))` for finite `B`, and `k = 0` for
    `B = +∞`. The positive-parameter conditions `A > 0`, `k_B > 0`, `T > 0`
    are stated explicitly on the theorems. -/
noncomputable def rateConstant (A kB T : ℝ) (B : WithTop ℝ) : ℝ :=
  if h : B = ⊤ then 0 else A * Real.exp (-(B.untop h) / (kB * T))

/-- Rate constant `k(D)` of a model on domain `D`:
    `k(D) = A * exp(-B(D) / (k_B * T))` when `B(D)` is finite and `0` when
    `B(D) = +∞`. -/
noncomputable def domainRate {Q : Type*} (M : ConfinementModel Q) (A kB T : ℝ)
    (D : Set Q) : ℝ :=
  rateConstant A kB T (domainBarrier M D)

/-- Unit and reference convention for the hard-confinement model. -/
def rimconfConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "B(D), k(D), F, F_R, A, k_B, T"
  unit := "F, F_R and B(D) are energies; A and k(D) are rate constants (inverse time); k_B T is an energy with k_B > 0 and T > 0"
  reference := "common reactant reference F_R for the selected nonradiative funnel C; no additional thermodynamic standard state is introduced"

end RIMCONF
end

/- ===== Proofs/Basic.lean ===== -/
/-
  Basic barrier, rate, and path-obstruction lemmas for TH-000234 (RIMCONF).
-/

noncomputable section

open Classical

namespace RIMCONF

/-- When `D ∩ C` is empty, the extended barrier convention gives `B(D) = +∞`. -/
lemma barrier_eq_top_of_empty {Q : Type*} (F : Q → ℝ) (FR : ℝ) {D C : Set Q}
    (hempty : D ∩ C = ∅) :
    barrier F FR D C = ⊤ := by
  unfold barrier
  rw [hempty]
  simp

/-- Under `F(q) ≥ FR` on `D ∩ C`, a nonempty funnel intersection yields a
    finite barrier (`B(D) ≠ +∞`). -/
lemma barrier_not_top_of_nonempty {Q : Type*} (F : Q → ℝ) (FR : ℝ)
    {D C : Set Q} (hne : (D ∩ C).Nonempty)
    (hF : ∀ q ∈ D ∩ C, FR ≤ F q) :
    barrier F FR D C ≠ ⊤ := by
  rcases hne with ⟨q0, hq0⟩
  unfold barrier
  have hbdd : BddBelow ((fun q => (F q - FR : WithTop ℝ)) '' (D ∩ C)) := by
    refine ⟨(0 : WithTop ℝ), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr (hF q hq))
  have hmem : ((F q0 - FR : ℝ) : WithTop ℝ) ∈
      ((fun q => (F q - FR : WithTop ℝ)) '' (D ∩ C)) := ⟨q0, hq0, rfl⟩
  have hle : sInf ((fun q => (F q - FR : WithTop ℝ)) '' (D ∩ C)) ≤
      ((F q0 - FR : ℝ) : WithTop ℝ) := csInf_le hbdd hmem
  intro htop
  rw [htop] at hle
  exact (not_le_of_gt (WithTop.coe_lt_top (F q0 - FR)) hle)

/-- Inclusion of accessible domains lowers (or keeps) the barrier infimum:
    if `D₁ ⊆ D₂`, `D₁ ∩ C` is nonempty, and `F(q) ≥ FR` on `D₂ ∩ C`, then
    `B(D₂) ≤ B(D₁)`. -/
lemma barrier_le_of_subset {Q : Type*} (F : Q → ℝ) (FR : ℝ) {D₁ D₂ C : Set Q}
    (hsub : D₁ ⊆ D₂) (hne : (D₁ ∩ C).Nonempty)
    (hF : ∀ q ∈ D₂ ∩ C, FR ≤ F q) :
    barrier F FR D₂ C ≤ barrier F FR D₁ C := by
  unfold barrier
  have hsub_img : ((fun q => (F q - FR : WithTop ℝ)) '' (D₁ ∩ C)) ⊆
      ((fun q => (F q - FR : WithTop ℝ)) '' (D₂ ∩ C)) := by
    rintro _ ⟨q, ⟨hqD, hqC⟩, rfl⟩
    exact ⟨q, ⟨hsub hqD, hqC⟩, rfl⟩
  have hbdd : BddBelow ((fun q => (F q - FR : WithTop ℝ)) '' (D₂ ∩ C)) := by
    refine ⟨(0 : WithTop ℝ), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr (hF q hq))
  rcases hne with ⟨q0, hq0⟩
  have hne_img : ((fun q => (F q - FR : WithTop ℝ)) '' (D₁ ∩ C)).Nonempty :=
    ⟨_, q0, hq0, rfl⟩
  exact csInf_le_csInf hbdd hne_img hsub_img

/-- Rate constants are nonnegative when `A ≥ 0`, including the `B = +∞`
    convention `k = 0`. -/
lemma rateConstant_nonneg {A : ℝ} (hA : 0 ≤ A) (kB T : ℝ) (B : WithTop ℝ) :
    0 ≤ rateConstant A kB T B := by
  unfold rateConstant
  split_ifs with h
  · exact le_refl 0
  · exact mul_nonneg hA (Real.exp_pos _).le

/-- At infinite barrier, the rate constant vanishes. -/
lemma rateConstant_top (A kB T : ℝ) : rateConstant A kB T ⊤ = 0 := by
  simp [rateConstant]

/-- At a finite barrier `b`, the rate constant is `A exp(-b / (kB T))`. -/
lemma rateConstant_coe (A kB T b : ℝ) :
    rateConstant A kB T (b : WithTop ℝ) =
      A * Real.exp (-b / (kB * T)) := by
  simp [rateConstant]

/-- The rate constant is antitone in the extended barrier for `A > 0`,
    `k_B > 0`, `T > 0`: larger barriers give smaller (or equal) rates. -/
lemma rateConstant_antitone {A kB T : ℝ} (hA : 0 < A) (hkB : 0 < kB)
    (hT : 0 < T) {B₁ B₂ : WithTop ℝ} (hle : B₁ ≤ B₂) :
    rateConstant A kB T B₂ ≤ rateConstant A kB T B₁ := by
  by_cases h2 : B₂ = ⊤
  · rw [h2, rateConstant_top]
    exact rateConstant_nonneg (le_of_lt hA) kB T B₁
  · have h1 : B₁ ≠ ⊤ := by
      intro h1top
      apply h2
      exact WithTop.top_le_iff.mp (h1top ▸ hle)
    obtain ⟨b1, hb1⟩ := WithTop.ne_top_iff_exists.mp h1
    obtain ⟨b2, hb2⟩ := WithTop.ne_top_iff_exists.mp h2
    rw [← hb1] at hle
    rw [← hb2] at hle
    have hb_le : b1 ≤ b2 := WithTop.coe_le_coe.mp hle
    rw [← hb1, ← hb2, rateConstant_coe, rateConstant_coe]
    have hden : 0 < kB * T := mul_pos hkB hT
    have hdiv : -b2 / (kB * T) ≤ -b1 / (kB * T) := by
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
    have hexp : Real.exp (-b2 / (kB * T)) ≤ Real.exp (-b1 / (kB * T)) :=
      Real.exp_le_exp.mpr hdiv
    exact mul_le_mul_of_nonneg_left hexp (le_of_lt hA)

/-- Model-level barrier monotonicity: if the aggregate funnel intersection is
    nonempty, then `B(Dagg) ≥ B(Dsol)`. -/
lemma model_barrier_mono {Q : Type*} (M : ConfinementModel Q)
    (hne : (M.Dagg ∩ M.C).Nonempty) :
    domainBarrier M M.Dsol ≤ domainBarrier M M.Dagg := by
  unfold domainBarrier
  exact barrier_le_of_subset M.F M.FR M.Dagg_subset_Dsol hne
    (fun q hq => M.energy_ge_reference q hq.1)

/-- Finite barrier on any accessible subdomain whose funnel intersection is
    nonempty, using `F(q) ≥ FR` on `Dsol`. -/
lemma model_barrier_ne_top_of_nonempty {Q : Type*} (M : ConfinementModel Q)
    {D : Set Q} (hDsub : D ⊆ M.Dsol) (hne : (D ∩ M.C).Nonempty) :
    domainBarrier M D ≠ ⊤ := by
  unfold domainBarrier
  exact barrier_not_top_of_nonempty M.F M.FR hne
    (fun q hq => M.energy_ge_reference q (hDsub hq.1))

/-- If `Dagg ∩ C = ∅`, no continuous path whose image lies entirely in `Dagg`
    can reach `C`. -/
lemma no_continuous_path_reaches {Q : Type*} [TopologicalSpace Q]
    {Dagg C : Set Q} (hempty : Dagg ∩ C = ∅) :
    ¬ ∃ γ : ℝ → Q, Continuous γ ∧ (∀ t, γ t ∈ Dagg) ∧ ∃ t, γ t ∈ C := by
  rintro ⟨γ, _hcont, hD, t, htC⟩
  have hmem : γ t ∈ Dagg ∩ C := ⟨hD t, htC⟩
  rw [hempty] at hmem
  exact hmem

/-- Model-level rate inequality: with shared `A > 0`, `k_B > 0`, `T > 0`,
    `k(Dagg) ≤ k(Dsol)`. The case `Dagg ∩ C = ∅` uses the convention
    `B(Dagg) = +∞`, hence `k(Dagg) = 0 ≤ k(Dsol)`. -/
lemma model_rate_le {Q : Type*} (M : ConfinementModel Q) {A kB T : ℝ}
    (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) :
    domainRate M A kB T M.Dagg ≤ domainRate M A kB T M.Dsol := by
  unfold domainRate
  by_cases hne : (M.Dagg ∩ M.C).Nonempty
  · have hbar : domainBarrier M M.Dsol ≤ domainBarrier M M.Dagg :=
      model_barrier_mono M hne
    exact rateConstant_antitone hA hkB hT hbar
  · have hempty : M.Dagg ∩ M.C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have htop : domainBarrier M M.Dagg = ⊤ := by
      unfold domainBarrier
      exact barrier_eq_top_of_empty M.F M.FR hempty
    rw [htop, rateConstant_top]
    exact rateConstant_nonneg (le_of_lt hA) kB T _

end RIMCONF
end

/- ===== Proofs/Witness.lean ===== -/
/-
  Concrete non-vacuity and nontriviality witnesses for TH-000234 (RIMCONF).
-/

noncomputable section

open Classical

namespace RIMCONF

/-- Two-point witness free-energy landscape on `Bool`: `false ↦ 0`,
    `true ↦ 2`. -/
def witnessF : Bool → ℝ
  | false => 0
  | true => 2

/-- Solution-environment witness with no restriction of the accessible domain:
    `Dsol = univ`, `Dagg = {true}`, funnel `C = univ`, and `FR = 0`. -/
def witnessSolModel : ConfinementModel Bool where
  coordinate := MotionCoordinate.torsional
  F := witnessF
  FR := 0
  Dsol := Set.univ
  Dagg := {true}
  C := Set.univ
  Dagg_subset_Dsol := by intro q _; trivial
  energy_ge_reference := by
    intro q _
    cases q <;> norm_num [witnessF]

/-- Empty-funnel witness: aggregate domain `{true}` and funnel `{false}` are
    disjoint. -/
def witnessEmptyModel : ConfinementModel Bool where
  coordinate := MotionCoordinate.vibrational
  F := witnessF
  FR := 0
  Dsol := Set.univ
  Dagg := {true}
  C := {false}
  Dagg_subset_Dsol := by intro q _; trivial
  energy_ge_reference := by
    intro q _
    cases q <;> norm_num [witnessF]

/-- Unconfined aggregate witness: `Dagg = Dsol = univ`, so aggregation imposes
    no additional restriction and need not raise the barrier. -/
def witnessNoConfinementModel : ConfinementModel Bool where
  coordinate := MotionCoordinate.torsional
  F := witnessF
  FR := 0
  Dsol := Set.univ
  Dagg := Set.univ
  C := Set.univ
  Dagg_subset_Dsol := by intro q _; trivial
  energy_ge_reference := by
    intro q _
    cases q <;> norm_num [witnessF]

lemma witness_sol_barrier :
    domainBarrier witnessSolModel witnessSolModel.Dsol = ((0 : ℝ) : WithTop ℝ) := by
  unfold domainBarrier barrier
  simp [witnessSolModel, witnessF]

lemma witness_agg_barrier :
    domainBarrier witnessSolModel witnessSolModel.Dagg = ((2 : ℝ) : WithTop ℝ) := by
  unfold domainBarrier barrier
  simp [witnessSolModel, witnessF]

lemma witness_empty_disjoint :
    witnessEmptyModel.Dagg ∩ witnessEmptyModel.C = ∅ := by
  ext q
  simp [witnessEmptyModel]

lemma witness_empty_agg_barrier :
    domainBarrier witnessEmptyModel witnessEmptyModel.Dagg = ⊤ := by
  unfold domainBarrier barrier
  rw [witness_empty_disjoint]
  simp

lemma witness_empty_sol_barrier :
    domainBarrier witnessEmptyModel witnessEmptyModel.Dsol = ((0 : ℝ) : WithTop ℝ) := by
  unfold domainBarrier barrier
  simp [witnessEmptyModel, witnessF]

lemma witness_no_confinement_barriers_equal :
    domainBarrier witnessNoConfinementModel witnessNoConfinementModel.Dagg =
      domainBarrier witnessNoConfinementModel witnessNoConfinementModel.Dsol := by
  rfl

lemma witness_sol_rate :
    domainRate witnessSolModel 1 1 1 witnessSolModel.Dsol = 1 := by
  unfold domainRate
  rw [witness_sol_barrier, rateConstant_coe]
  norm_num

lemma witness_agg_rate :
    domainRate witnessSolModel 1 1 1 witnessSolModel.Dagg = Real.exp (-2) := by
  unfold domainRate
  rw [witness_agg_barrier, rateConstant_coe]
  norm_num

lemma witness_empty_agg_rate :
    domainRate witnessEmptyModel 1 1 1 witnessEmptyModel.Dagg = 0 := by
  unfold domainRate
  rw [witness_empty_agg_barrier]
  exact rateConstant_top 1 1 1

lemma witness_empty_sol_rate :
    domainRate witnessEmptyModel 1 1 1 witnessEmptyModel.Dsol = 1 := by
  unfold domainRate
  rw [witness_empty_sol_barrier, rateConstant_coe]
  norm_num

lemma witness_strict_barrier_order :
    domainBarrier witnessSolModel witnessSolModel.Dsol <
      domainBarrier witnessSolModel witnessSolModel.Dagg := by
  rw [witness_sol_barrier, witness_agg_barrier]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

lemma witness_rate_order :
    domainRate witnessSolModel 1 1 1 witnessSolModel.Dagg <
      domainRate witnessSolModel 1 1 1 witnessSolModel.Dsol := by
  rw [witness_agg_rate, witness_sol_rate]
  simp

end RIMCONF
end

/- ===== Statements.lean ===== -/
/-
  Main statements for TH-000234 (RIMCONF): Restriction of Intramolecular
  Motion by Accessible-Configuration Confinement.

  The statements formalize the hard-confinement working model:
  * barrier monotonicity `B(Dagg) ≥ B(Dsol)` when `Dagg ∩ C` is nonempty;
  * obstruction of continuous paths in `Dagg` from reaching `C` when
    `Dagg ∩ C = ∅`;
  * the rate inequality `k(Dagg) ≤ k(Dsol)` for shared `A > 0`, `k_B > 0`,
    `T > 0`;
  * the torsional/RIR and vibrational/RIV coordinate reading.
-/

noncomputable section

open Classical

namespace RIMCONF

/-- Selecting torsional coordinates gives the RIR acronym. -/
theorem torsional_is_RIR : MotionCoordinate.torsional.acronym = "RIR" := rfl

/-- Selecting vibrational coordinates gives the RIV acronym. -/
theorem vibrational_is_RIV : MotionCoordinate.vibrational.acronym = "RIV" := rfl

/-- Barrier monotonicity from domain inclusion: if `Dagg ∩ C` is nonempty,
    then the aggregate barrier is at least the solution barrier,
    `B(Dagg) ≥ B(Dsol)`. -/
theorem barrier_agg_ge_sol {Q : Type*} (M : ConfinementModel Q)
    (hne : (M.Dagg ∩ M.C).Nonempty) :
    domainBarrier M M.Dsol ≤ domainBarrier M M.Dagg :=
  model_barrier_mono M hne

/-- Under `F(q) ≥ FR` on `Dsol`, any nonempty funnel intersection over an
    accessible subdomain has a finite barrier (`B(D) ≠ +∞`). -/
theorem barrier_finite_of_nonempty {Q : Type*} (M : ConfinementModel Q)
    {D : Set Q} (hDsub : D ⊆ M.Dsol) (hne : (D ∩ M.C).Nonempty) :
    domainBarrier M D ≠ ⊤ :=
  model_barrier_ne_top_of_nonempty M hDsub hne

/-- When `Dagg ∩ C = ∅`, no continuous path lying entirely in `Dagg` can
    reach `C`. -/
theorem no_path_from_agg_reaches_C {Q : Type*} [TopologicalSpace Q]
    (M : ConfinementModel Q) (hempty : M.Dagg ∩ M.C = ∅) :
    ¬ ∃ γ : ℝ → Q, Continuous γ ∧ (∀ t, γ t ∈ M.Dagg) ∧ ∃ t, γ t ∈ M.C :=
  no_continuous_path_reaches hempty

/-- Rate inequality for the hard-confinement model: with shared `A > 0`,
    `k_B > 0`, and `T > 0`, `k(Dagg) ≤ k(Dsol)`. -/
theorem rate_agg_le_sol {Q : Type*} (M : ConfinementModel Q) {A kB T : ℝ}
    (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) :
    domainRate M A kB T M.Dagg ≤ domainRate M A kB T M.Dsol :=
  model_rate_le M hA hkB hT

/-- Unpacked raw-set rate inequality: the structure `ConfinementModel` only
    packages `Dagg ⊆ Dsol` and `F ≥ FR` on `Dsol`. For any configuration space
    `Q`, free-energy function `F`, reference `FR`, domains `Dagg ⊆ Dsol`, and
    funnel `C`, with `F(q) ≥ FR` on `Dsol`, the barrier-based rate obeys
    `k(Dagg) ≤ k(Dsol)`. -/
theorem confinement_rate_le_unpacked {Q : Type*} (F : Q → ℝ) (FR : ℝ)
    {Dagg Dsol C : Set Q} (hsub : Dagg ⊆ Dsol)
    (hF : ∀ q ∈ Dsol, FR ≤ F q) {A kB T : ℝ}
    (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) :
    rateConstant A kB T (barrier F FR Dagg C) ≤
      rateConstant A kB T (barrier F FR Dsol C) := by
  let M : ConfinementModel Q :=
    { coordinate := MotionCoordinate.torsional
      F := F
      FR := FR
      Dsol := Dsol
      Dagg := Dagg
      C := C
      Dagg_subset_Dsol := hsub
      energy_ge_reference := hF }
  simpa [domainRate, domainBarrier, M] using model_rate_le M hA hkB hT

/-- Unpacked raw-set barrier monotonicity corresponding to the card's
    inclusion argument. -/
theorem barrier_le_of_subset_unpacked {Q : Type*} (F : Q → ℝ) (FR : ℝ)
    {Dagg Dsol C : Set Q} (hsub : Dagg ⊆ Dsol)
    (hne : (Dagg ∩ C).Nonempty) (hF : ∀ q ∈ Dsol ∩ C, FR ≤ F q) :
    barrier F FR Dsol C ≤ barrier F FR Dagg C :=
  barrier_le_of_subset F FR hsub hne hF

/-- **Primary theorem.** Consequences of accessible-configuration
    hard confinement in the working model:

    1. If `Dagg ∩ C` is nonempty, inclusion gives `B(Dagg) ≥ B(Dsol)`.
    2. If `Dagg ∩ C = ∅`, no continuous path lying entirely in `Dagg` can
       reach `C`.
    3. With shared `A > 0`, `k_B > 0`, and `T > 0`, the Arrhenius-type rates
       satisfy `k(Dagg) ≤ k(Dsol)`.

    The model does not assert that every aggregate confines coordinates,
    raises barriers, or increases emission, and it excludes soft friction,
    electronic-coupling changes, and new emissive species. -/
theorem rimconf_main {Q : Type*} [TopologicalSpace Q] (M : ConfinementModel Q)
    {A kB T : ℝ} (hA : 0 < A) (hkB : 0 < kB) (hT : 0 < T) :
    (∀ (_hne : (M.Dagg ∩ M.C).Nonempty),
        domainBarrier M M.Dsol ≤ domainBarrier M M.Dagg) ∧
    (M.Dagg ∩ M.C = ∅ →
        ¬ ∃ γ : ℝ → Q, Continuous γ ∧ (∀ t, γ t ∈ M.Dagg) ∧ ∃ t, γ t ∈ M.C) ∧
    domainRate M A kB T M.Dagg ≤ domainRate M A kB T M.Dsol := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    exact barrier_agg_ge_sol M hne
  · intro hempty
    exact no_path_from_agg_reaches_C M hempty
  · exact rate_agg_le_sol M hA hkB hT

end RIMCONF
end
