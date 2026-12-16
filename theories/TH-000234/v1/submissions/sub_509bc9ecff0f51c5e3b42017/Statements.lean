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
import Proofs.Basic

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
