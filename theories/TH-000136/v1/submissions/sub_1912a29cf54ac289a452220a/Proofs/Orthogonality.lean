/-
  Rouse Normal Modes — discrete cosine orthogonality.
  Rouse 简正模 — 离散余弦正交性。

  Proves the finite cosine sums and the orthogonality/normalization of the
  Rouse modes, with norm² `N/2` for internal modes and cross terms zero.
  证明有限余弦和以及 Rouse 模式的正交归一性：内模范数平方为 `N/2`，交叉项为零。
-/
import Proofs.Basic

open Finset
open scoped BigOperators

namespace Rouse

noncomputable section

/-! ### Finite cosine sums / 有限余弦和 -/

lemma sin_mul_sum_cosKernel (N : ℕ) (a : ℝ) :
    Real.sin (a / 2) * ∑ j ∈ range N, Real.cos (a * ((j : ℝ) + 1 / 2)) =
      Real.sin ((N : ℝ) * a) / 2 := by
  have h := Real.sin_mul_sum_cos N a (a / 2)
  have h1 : ∀ i : ℕ, Real.cos (a * (i : ℝ) + a / 2) =
      Real.cos (a * ((i : ℝ) + 1 / 2)) := by
    intro i
    congr 1
    ring
  simp_rw [h1] at h
  rw [h]
  have h3 : (((N : ℝ) - 1) * a / 2 + a / 2) = (N : ℝ) * a / 2 := by ring
  rw [h3]
  have hsin : Real.sin ((N : ℝ) * a) =
      2 * Real.sin ((N : ℝ) * a / 2) * Real.cos ((N : ℝ) * a / 2) := by
    conv_lhs => rw [show (N : ℝ) * a = 2 * ((N : ℝ) * a / 2) by ring]
    rw [Real.sin_two_mul]
  rw [hsin]
  ring

lemma sin_ne_zero_of_bounds {x : ℝ} (hx0 : x ≠ 0) (hxm : -Real.pi < x) (hxp : x < Real.pi) :
    Real.sin x ≠ 0 := by
  rw [Real.sin_ne_zero_iff]
  intro n hn
  have hn0 : n = 0 := by
    rcases lt_trichotomy n 0 with h | h | h
    · have hle : (n : ℝ) ≤ -1 := by
        exact_mod_cast (by omega : n ≤ -1)
      have : (n : ℝ) * Real.pi ≤ -Real.pi := by nlinarith [Real.pi_pos]
      linarith
    · exact h
    · have hge : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n)
      have : (n : ℝ) * Real.pi ≥ Real.pi := by nlinarith [Real.pi_pos]
      linarith
  subst hn0
  simp at hn
  exact hx0 hn.symm

lemma cos_mul_cos_eq (A B : ℝ) :
    Real.cos A * Real.cos B = (Real.cos (A - B) + Real.cos (A + B)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]
  ring

lemma cosKernel_product_expand (N p q j : ℕ) :
    cosKernel N p j * cosKernel N q j =
      (Real.cos ((((p : ℝ) - (q : ℝ)) * Real.pi / (N : ℝ)) * ((j : ℝ) + 1 / 2)) +
       Real.cos ((((p : ℝ) + (q : ℝ)) * Real.pi / (N : ℝ)) * ((j : ℝ) + 1 / 2))) / 2 := by
  rw [cosKernel_eq N p j, cosKernel_eq N q j, cos_mul_cos_eq]
  have e1 : (p : ℝ) * Real.pi / (N : ℝ) * ((j : ℝ) + 1 / 2) -
        (q : ℝ) * Real.pi / (N : ℝ) * ((j : ℝ) + 1 / 2) =
      (((p : ℝ) - (q : ℝ)) * Real.pi / (N : ℝ)) * ((j : ℝ) + 1 / 2) := by ring
  have e2 : (p : ℝ) * Real.pi / (N : ℝ) * ((j : ℝ) + 1 / 2) +
        (q : ℝ) * Real.pi / (N : ℝ) * ((j : ℝ) + 1 / 2) =
      (((p : ℝ) + (q : ℝ)) * Real.pi / (N : ℝ)) * ((j : ℝ) + 1 / 2) := by ring
  rw [e1, e2]

lemma cosKernel_inner_eq (N p q : ℕ) :
    ∑ j ∈ range N, cosKernel N p j * cosKernel N q j =
      ((∑ j ∈ range N,
          Real.cos ((((p : ℝ) - (q : ℝ)) * Real.pi / (N : ℝ)) * ((j : ℝ) + 1 / 2))) +
       (∑ j ∈ range N,
          Real.cos ((((p : ℝ) + (q : ℝ)) * Real.pi / (N : ℝ)) * ((j : ℝ) + 1 / 2)))) / 2 := by
  simp_rw [cosKernel_product_expand]
  rw [← Finset.sum_div]
  rw [Finset.sum_add_distrib]

lemma sum_cos_shift_zero (N : ℕ) :
    ∑ j ∈ range N, Real.cos (0 * ((j : ℝ) + 1 / 2)) = (N : ℝ) := by
  simp

lemma sum_cos_shift_eq_zero {N : ℕ} {a : ℝ}
    (hsin : Real.sin ((N : ℝ) * a) = 0) (hsh : Real.sin (a / 2) ≠ 0) :
    ∑ j ∈ range N, Real.cos (a * ((j : ℝ) + 1 / 2)) = 0 := by
  have h := sin_mul_sum_cosKernel N a
  rw [hsin] at h
  simp only [zero_div] at h
  exact (mul_eq_zero.mp h).resolve_left hsh

/-! ### Bounds for the trigonometric arguments
    三角自变量的界 -/

lemma abs_pi_mul_sub_div_lt_pi (N p q : ℕ) (hN : 0 < N) (hp : p < N) (hq : q < N) :
    |(((p : ℝ) - (q : ℝ)) * Real.pi / (N : ℝ))| < Real.pi := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpN : (p : ℝ) ≤ (N : ℝ) - 1 := by
    have h : (p : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p ≤ N - 1)
    rwa [Nat.cast_sub (by omega : 1 ≤ N)] at h
  have hqN : (q : ℝ) ≤ (N : ℝ) - 1 := by
    have h : (q : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q ≤ N - 1)
    rwa [Nat.cast_sub (by omega : 1 ≤ N)] at h
  have hpq_abs : |(p : ℝ) - (q : ℝ)| < (N : ℝ) := by
    rw [abs_lt]
    constructor <;> linarith
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hNpos]
  rw [div_lt_iff₀ hNpos]
  nlinarith [hpq_abs, Real.pi_pos, hNpos]

lemma abs_pi_mul_add_div_lt_two_pi (N p q : ℕ) (hN : 0 < N) (hp : p < N) (hq : q < N) :
    |(((p : ℝ) + (q : ℝ)) * Real.pi / (N : ℝ))| < 2 * Real.pi := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpN : (p : ℝ) ≤ (N : ℝ) - 1 := by
    have h : (p : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p ≤ N - 1)
    rwa [Nat.cast_sub (by omega : 1 ≤ N)] at h
  have hqN : (q : ℝ) ≤ (N : ℝ) - 1 := by
    have h : (q : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : q ≤ N - 1)
    rwa [Nat.cast_sub (by omega : 1 ≤ N)] at h
  have hpq_nonneg : 0 ≤ (p : ℝ) + (q : ℝ) := by positivity
  have hpq_lt : (p : ℝ) + (q : ℝ) < 2 * (N : ℝ) := by linarith
  rw [abs_of_nonneg (by positivity)]
  rw [div_lt_iff₀ hNpos]
  nlinarith [Real.pi_pos, hNpos]

lemma abs_div_two_lt_pi {x : ℝ} (h : |x| < 2 * Real.pi) : |x / 2| < Real.pi := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.pi_pos]

lemma sin_nat_mul_sub_pi (N p q : ℕ) (hN : 0 < N) :
    Real.sin ((N : ℝ) * (((p : ℝ) - (q : ℝ)) * Real.pi / (N : ℝ))) = 0 := by
  rw [Real.sin_eq_zero_iff]
  refine ⟨(p : ℤ) - (q : ℤ), ?_⟩
  push_cast
  field_simp

lemma sin_nat_mul_add_pi (N p q : ℕ) (hN : 0 < N) :
    Real.sin ((N : ℝ) * (((p : ℝ) + (q : ℝ)) * Real.pi / (N : ℝ))) = 0 := by
  have h : (N : ℝ) * (((p : ℝ) + (q : ℝ)) * Real.pi / (N : ℝ)) =
      ((p + q : ℕ) : ℝ) * Real.pi := by
    push_cast
    field_simp
  rw [h, Real.sin_nat_mul_pi]

lemma sin_nat_mul_two_pi (N p : ℕ) (hN : 0 < N) :
    Real.sin ((N : ℝ) * (((p : ℝ) + (p : ℝ)) * Real.pi / (N : ℝ))) = 0 := by
  have h : (N : ℝ) * (((p : ℝ) + (p : ℝ)) * Real.pi / (N : ℝ)) =
      ((2 * p : ℕ) : ℝ) * Real.pi := by
    push_cast
    field_simp
    ring
  rw [h, Real.sin_nat_mul_pi]

/-! ### Orthogonality / 正交性 -/

lemma cosKernel_inner_self_zero (N : ℕ) :
    ∑ j ∈ range N, cosKernel N 0 j * cosKernel N 0 j = (N : ℝ) := by
  simp [cosKernel]

lemma cosKernel_inner_self_pos (N p : ℕ) (hN : 0 < N) (hp0 : 0 < p) (hpN : p < N) :
    ∑ j ∈ range N, cosKernel N p j * cosKernel N p j = (N : ℝ) / 2 := by
  rw [cosKernel_inner_eq]
  have h1 : (∑ j ∈ range N,
      Real.cos ((((p : ℝ) - (p : ℝ)) * Real.pi / (N : ℝ)) * ((j : ℝ) + 1 / 2))) = (N : ℝ) := by
    have hzero : (((p : ℝ) - (p : ℝ)) * Real.pi / (N : ℝ)) = 0 := by ring
    rw [hzero, sum_cos_shift_zero]
  have h2 : (∑ j ∈ range N,
      Real.cos ((((p : ℝ) + (p : ℝ)) * Real.pi / (N : ℝ)) * ((j : ℝ) + 1 / 2))) = 0 := by
    apply sum_cos_shift_eq_zero
    · exact sin_nat_mul_two_pi N p hN
    · have harg : (((p : ℝ) + (p : ℝ)) * Real.pi / (N : ℝ)) / 2 =
          (p : ℝ) * Real.pi / (N : ℝ) := by
        field_simp
        ring
      rw [harg]
      apply sin_ne_zero_of_bounds
      · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
        positivity
      · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
        have hx : 0 < (p : ℝ) * Real.pi / (N : ℝ) := by positivity
        nlinarith [Real.pi_pos]
      · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hpN' : (p : ℝ) < (N : ℝ) := by exact_mod_cast hpN
        rw [div_lt_iff₀ hNpos]
        nlinarith [Real.pi_pos, hpN']
  rw [h1, h2]
  ring

lemma cosKernel_inner_offdiag (N p q : ℕ) (hN : 0 < N) (hp : p < N) (hq : q < N)
    (hpq : p ≠ q) :
    ∑ j ∈ range N, cosKernel N p j * cosKernel N q j = 0 := by
  rw [cosKernel_inner_eq]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpN' : (p : ℝ) < (N : ℝ) := by exact_mod_cast hp
  have hqN' : (q : ℝ) < (N : ℝ) := by exact_mod_cast hq
  have hNN : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (∑ j ∈ range N,
      Real.cos ((((p : ℝ) - (q : ℝ)) * Real.pi / (N : ℝ)) * ((j : ℝ) + 1 / 2))) = 0 := by
    apply sum_cos_shift_eq_zero
    · exact sin_nat_mul_sub_pi N p q hN
    · apply sin_ne_zero_of_bounds
      · intro hzero
        apply hpq
        have hzero' : (p : ℝ) - (q : ℝ) = 0 := by
          field_simp [hNN, hpi] at hzero
          nlinarith [Real.pi_pos]
        exact_mod_cast (sub_eq_zero.mp hzero')
      · have habs := abs_pi_mul_sub_div_lt_pi N p q hN hp hq
        have h2 : |(((p : ℝ) - (q : ℝ)) * Real.pi / (N : ℝ)) / 2| < Real.pi :=
          abs_div_two_lt_pi (by linarith [Real.pi_pos])
        exact (abs_lt.mp h2).1
      · have habs := abs_pi_mul_sub_div_lt_pi N p q hN hp hq
        have h2 : |(((p : ℝ) - (q : ℝ)) * Real.pi / (N : ℝ)) / 2| < Real.pi :=
          abs_div_two_lt_pi (by linarith [Real.pi_pos])
        exact (abs_lt.mp h2).2
  have h2 : (∑ j ∈ range N,
      Real.cos ((((p : ℝ) + (q : ℝ)) * Real.pi / (N : ℝ)) * ((j : ℝ) + 1 / 2))) = 0 := by
    apply sum_cos_shift_eq_zero
    · exact sin_nat_mul_add_pi N p q hN
    · apply sin_ne_zero_of_bounds
      · have hpnn : (0 : ℝ) ≤ (p : ℝ) := by positivity
        have hqnn : (0 : ℝ) ≤ (q : ℝ) := by positivity
        have hpos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by
          rcases Nat.eq_zero_or_pos p with h | h
          · subst h
            have hq0 : q ≠ 0 := by intro hq0; apply hpq; omega
            have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq0)
            linarith
          · have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h
            linarith
        positivity
      · have habs := abs_pi_mul_add_div_lt_two_pi N p q hN hp hq
        have h2 : |(((p : ℝ) + (q : ℝ)) * Real.pi / (N : ℝ)) / 2| < Real.pi :=
          abs_div_two_lt_pi habs
        exact (abs_lt.mp h2).1
      · have habs := abs_pi_mul_add_div_lt_two_pi N p q hN hp hq
        have h2 : |(((p : ℝ) + (q : ℝ)) * Real.pi / (N : ℝ)) / 2| < Real.pi :=
          abs_div_two_lt_pi habs
        exact (abs_lt.mp h2).2
  rw [h1, h2]
  ring

end
end Rouse
