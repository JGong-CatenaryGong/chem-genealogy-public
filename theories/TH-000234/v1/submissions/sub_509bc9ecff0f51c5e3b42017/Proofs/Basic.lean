/-
  Basic barrier, rate, and path-obstruction lemmas for TH-000234 (RIMCONF).
-/
import Definitions
import Mathlib.Tactic.Linarith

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
