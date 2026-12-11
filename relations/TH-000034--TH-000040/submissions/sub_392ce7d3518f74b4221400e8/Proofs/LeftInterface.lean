/-
  LEFT INTERFACE (relation task): Marcus Electron Transfer, TH-000034, version 3.
  Source submission: sub_89ea8a45ba53a9d15f9c46e4.
  This is a verbatim copy of the accepted left formality; only the original local
  `import` lines are consolidated into the single import block below. Declaration
  names and signatures are unchanged. (Definitions, Statements, Characterization,
  and the unit witness.)
-/
import ChemLean.Kernel.Kinetics
import Mathlib.Tactic.Linarith


namespace MarcusET

noncomputable def barrier (L x : ℝ) : ℝ := (L - x)^2 / (4 * L)

noncomputable def rateLaw (kB T A L : ℝ) : ChemLean.Kernel.RateLaw where
  rate x := A * Real.exp (-(barrier L x) / (kB * T))
  convention := ⟨"k(x)", "1/time", "x is the driving-force energy per event"⟩

end MarcusET


namespace MarcusET

def inverted (L : ℝ) (k : ℝ → ℝ) : Prop :=
  ∀ x₁ x₂ : ℝ, L < x₁ → x₁ < x₂ → k x₂ < k x₁

end MarcusET


namespace MarcusET

theorem characterization {kB T A L : ℝ} (hB : 0 < kB) (hT : 0 < T) :
    ((∀ x, 0 < (rateLaw kB T A L).rate x) ∧ inverted L (rateLaw kB T A L).rate) ↔
      0 < A ∧ 0 < L := by
  have heat := mul_pos hB hT
  constructor
  · rintro ⟨positive, decreasing⟩
    have hA : 0 < A := by
      simpa [rateLaw, barrier] using positive L
    refine ⟨hA, ?_⟩
    have sample := decreasing (L + 1) (L + 2) (by linarith) (by linarith)
    change A * Real.exp _ < A * Real.exp _ at sample
    have exponent := Real.exp_lt_exp.mp ((mul_lt_mul_iff_right₀ hA).mp sample)
    have rise := neg_lt_neg_iff.mp ((div_lt_div_iff_of_pos_right heat).mp exponent)
    by_contra! nonpos
    have squares : (L - (L + 1))^2 ≤ (L - (L + 2))^2 := by nlinarith
    have fall := mul_le_mul_of_nonpos_right squares (inv_nonpos.mpr (show 4 * L ≤ 0 by linarith))
    exact (not_lt_of_ge (by simpa [barrier, div_eq_mul_inv] using fall)) rise
  · rintro ⟨hA, hL⟩
    refine ⟨fun x => mul_pos hA (Real.exp_pos _), ?_⟩
    intro x₁ x₂ h₁ h₂
    apply mul_lt_mul_of_pos_left _ hA
    apply Real.exp_lt_exp.mpr
    apply (div_lt_div_iff_of_pos_right heat).mpr
    apply neg_lt_neg
    apply (div_lt_div_iff_of_pos_right (show 0 < 4 * L by linarith)).mpr
    nlinarith [mul_pos (sub_pos.mpr h₂) (show 0 < x₁ + x₂ - 2 * L by linarith)]

theorem unit_example : 0 < (rateLaw 1 1 1 1).rate 3 ∧
    (rateLaw 1 1 1 1).rate 3 < (rateLaw 1 1 1 1).rate 2 := by
  have h := (characterization (kB := 1) (T := 1) (A := 1) (L := 1)
    zero_lt_one zero_lt_one).mpr ⟨zero_lt_one, zero_lt_one⟩
  exact ⟨h.1 3, h.2 2 3 (by norm_num) (by norm_num)⟩

end MarcusET
