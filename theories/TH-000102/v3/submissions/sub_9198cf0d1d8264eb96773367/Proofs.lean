/-
  TH-000102 — Manley–Rowe 光子通量关系
  `Proofs.lean`：辅助引理（桥接与代数事实）。
  Auxiliary lemmas: bridging equalities and algebraic facts.
-/
import Statements

noncomputable section

namespace MANLEY

/-! ## ① 桥接引理：把定义化的组合改写成可用的函数形式
       Bridging lemmas: rewrite the defined combinations into usable function form -/

/-- `invSumF P Q = P + Q`。 -/
theorem invSumF_eq_add (P Q : Profile) : invSumF P Q = P + Q := by
  funext z
  simp [invSumF]

/-- `invDiffF P Q = P - Q`。 -/
theorem invDiffF_eq_sub (P Q : Profile) : invDiffF P Q = P - Q := by
  funext z
  simp [invDiffF]

/-- `totalIntensity` 的右结合展开。 / `totalIntensity` in explicit left-associated form. -/
theorem totalIntensity_eq (hbar w1 w2 w3 : ℝ) (P1 P2 P3 : Profile) :
    totalIntensity hbar w1 w2 w3 P1 P2 P3
      = (weighted hbar w1 P1 + weighted hbar w2 P2) + weighted hbar w3 P3 := by
  funext z
  simp [totalIntensity, weighted]

/-- 单波的加权剖面就是 `ℏω` 乘剖面。 / A weighted profile is literally `ℏω` times the profile. -/
theorem weighted_apply (hbar omega : ℝ) (P : Profile) (z : ℝ) :
    weighted hbar omega P z = hbar * omega * P z := rfl

/-! ## ② 各组合的逐点斜率 / Pointwise slopes of the combinations -/

/-- `Φ₁ + Φ₃` 的斜率为零。 / The slope of `Φ₁ + Φ₃` vanishes. -/
theorem slope_sum13 (P1 P3 R : Profile) (z : ℝ)
    (h1 : HasDerivAt P1 (R z) z) (h3 : HasDerivAt P3 (-(R z)) z) :
    HasDerivAt (invSumF P1 P3) 0 z := by
  rw [invSumF_eq_add]
  simpa using h1.add h3

/-- `Φ₂ + Φ₃` 的斜率为零。 / The slope of `Φ₂ + Φ₃` vanishes. -/
theorem slope_sum23 (P2 P3 R : Profile) (z : ℝ)
    (h2 : HasDerivAt P2 (R z) z) (h3 : HasDerivAt P3 (-(R z)) z) :
    HasDerivAt (invSumF P2 P3) 0 z := by
  rw [invSumF_eq_add]
  simpa using h2.add h3

/-- `Φ₁ − Φ₂` 的斜率为零：两泵浦被同速率消耗。
    The slope of `Φ₁ − Φ₂` vanishes: both pumps are depleted at the same rate. -/
theorem slope_diff12 (P1 P2 R : Profile) (z : ℝ)
    (h1 : HasDerivAt P1 (R z) z) (h2 : HasDerivAt P2 (R z) z) :
    HasDerivAt (invDiffF P1 P2) 0 z := by
  rw [invDiffF_eq_sub]
  simpa using h1.sub h2

/-! ## ③ 总光强的斜率分解 / Splitting the total-intensity slope -/

/-- 总光强的斜率是三项之和。 / The total-intensity slope is the sum of three terms. -/
theorem totalIntensity_hasDerivAt (hbar w1 w2 w3 : ℝ) (P1 P2 P3 R : Profile) (z : ℝ)
    (h1 : HasDerivAt P1 (R z) z) (h2 : HasDerivAt P2 (R z) z) (h3 : HasDerivAt P3 (-(R z)) z) :
    HasDerivAt (totalIntensity hbar w1 w2 w3 P1 P2 P3)
      ((hbar * w1 * R z + hbar * w2 * R z) + hbar * w3 * (-(R z))) z := by
  rw [totalIntensity_eq]
  have t1 : HasDerivAt (weighted hbar w1 P1) (hbar * w1 * R z) z := h1.const_mul (hbar * w1)
  have t2 : HasDerivAt (weighted hbar w2 P2) (hbar * w2 * R z) z := h2.const_mul (hbar * w2)
  have t3 : HasDerivAt (weighted hbar w3 P3) (hbar * w3 * (-(R z))) z := h3.const_mul (hbar * w3)
  exact (t1.add t2).add t3

/-- 代数化：三项之和等于 `ℏ R(z)(ω₁ + ω₂ − ω₃)`。
    The three terms collapse to `ℏ R(z)(ω₁ + ω₂ − ω₃)`. -/
theorem slope_collapse (hbar w1 w2 w3 : ℝ) (r : ℝ) :
    (hbar * w1 * r + hbar * w2 * r) + hbar * w3 * (-r) = hbar * r * (w1 + w2 - w3) := by
  ring

/-- `ω₁ + ω₂ − ω₃ ≠ 0` 与频率失配等价。 / `ω₁ + ω₂ − ω₃ ≠ 0` is the same as frequency mismatch. -/
theorem mismatch_iff (w1 w2 w3 : ℝ) : w1 + w2 - w3 ≠ 0 ↔ w3 ≠ w1 + w2 := by
  constructor
  · intro h hw
    exact h (by rw [hw]; ring)
  · intro h hw
    exact h (by linarith)

/-! ## ④ 零斜率蕴含传播不变量 / Zero slope entails a propagation invariant -/

/-- **核心引理**：若剖面的斜率在每一点为零，则该剖面沿传播是常数。
    **Key lemma**: a profile whose slope vanishes everywhere is constant along `z`.

    这一步用 Mathlib 的中值定理形式 `is_const_of_deriv_eq_zero`，把逐点零斜率转成
    两点之间的等值，也就是卡片所说的“传播不变量”。
    This uses Mathlib's mean-value form `is_const_of_deriv_eq_zero` to turn a pointwise
    vanishing slope into equality at two planes, i.e. a propagation invariant. -/
theorem const_of_zero_slope (f : Profile) (h : ∀ z, HasDerivAt f 0 z) (a b : ℝ) : f a = f b := by
  have hd : Differentiable ℝ f := fun z => (h z).differentiableAt
  have hzero : ∀ z, deriv f z = 0 := fun z => (h z).deriv
  exact is_const_of_deriv_eq_zero hd hzero a b

/-- 斜率恒为零的函数版本：把已知斜率 `c` 化归到零斜率引理。
    The same for a known slope function `c` that vanishes identically. -/
theorem const_of_slope (f : Profile) (c : ℝ → ℝ) (h : ∀ z, HasDerivAt f (c z) z)
    (hc : ∀ z, c z = 0) (a b : ℝ) : f a = f b :=
  const_of_zero_slope f (fun z => by
    have hz := h z
    rw [hc z] at hz
    exact hz) a b

end MANLEY

end
