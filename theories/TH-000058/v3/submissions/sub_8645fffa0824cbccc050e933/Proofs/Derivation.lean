/-
  Theory TH-000058 — Slater- and Gaussian-Type Basis Functions
  Proofs.Derivation / 解析推导模块：核附近径向斜率（尖点）与 Gaussian 乘积/重叠积分.

  【中文】本模块证明卡片两处定量断言所对应的数学事实：
  1. 核附近的斜率（尖点）：1s Slater 径向因子 $e^{-\zeta r}$ 在核处斜率为 $-\zeta\ne 0$，而 s 型
     Gaussian 径向因子 $e^{-\alpha r^2}$ 在核处斜率为 0；因此任何单个 GTO（任意指数、任意非零归一化
     常数）都无法重现 STO 在核处的斜率，有限个 s 型 Gaussian 的收缩组合同样不能。
  2. 解析可积性：两个一维 Gaussian 原初的乘积仍是一个 Gaussian（Gaussian 乘积定理），由此两个 s 型
     GTO 的重叠积分可写成闭式 $\sqrt{\pi/(\alpha+\beta)}\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$。

  [English] This module proves the mathematical facts behind two quantitative assertions of the card:
  1. Slope at the nucleus (cusp): the 1s Slater radial factor $e^{-\zeta r}$ has slope $-\zeta\ne 0$ at
     the nucleus, while the s-type Gaussian radial factor $e^{-\alpha r^2}$ has slope 0 there; hence no
     single GTO (any exponent, any nonzero normalization constant) reproduces the STO slope at the
     nucleus, and neither does a finite contracted combination of s-type Gaussians.
  2. Analytic integrability: the product of two one-dimensional Gaussian primitives is again a Gaussian
     (Gaussian product theorem), so the overlap integral of two s-type GTOs has the closed form
     $\sqrt{\pi/(\alpha+\beta)}\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$.
-/
import Definitions

namespace BASIS

open scoped BigOperators

/-! ## Radial slopes at the nucleus -/

/--
【中文】1s Slater 径向因子等于 $e^{-\zeta r}$。

[English] The 1s Slater radial factor equals $e^{-\zeta r}$.
-/
theorem stoRadial_one_eq (ζ : ℝ) : stoRadial 1 ζ = fun r => Real.exp (-ζ * r) := by
  ext r
  simp [stoRadial]

/--
【中文】1s Slater 径向因子在核处（$r=0$）的导数为 $-\zeta$：Slater 轨道在核处有尖点。

[English] The derivative of the 1s Slater radial factor at the nucleus ($r=0$) is $-\zeta$: the Slater
orbital has a cusp at the nucleus.
-/
theorem stoRadial_one_hasDerivAt_zero (ζ : ℝ) : HasDerivAt (stoRadial 1 ζ) (-ζ) 0 := by
  rw [stoRadial_one_eq]
  have hlin : HasDerivAt (fun r : ℝ => -ζ * r) (-ζ * 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_mul (-ζ)
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-ζ * r))
      (Real.exp (-ζ * 0) * (-ζ * 1)) 0 := hlin.exp
  simpa using hexp

/--
【中文】`deriv (stoRadial 1 ζ) 0 = -ζ`。

[English] `deriv (stoRadial 1 ζ) 0 = -ζ`.
-/
theorem deriv_stoRadial_one_zero (ζ : ℝ) : deriv (stoRadial 1 ζ) 0 = -ζ :=
  (stoRadial_one_hasDerivAt_zero ζ).deriv

/--
【中文】2s Slater 径向因子等于 $r e^{-\zeta r}$。

[English] The 2s Slater radial factor equals $r e^{-\zeta r}$.
-/
theorem stoRadial_two_eq (ζ : ℝ) : stoRadial 2 ζ = fun r => r * Real.exp (-ζ * r) := by
  ext r
  simp [stoRadial]

/--
【中文】2s Slater 径向因子在核处的导数为 1（同样非零）。

[English] The derivative of the 2s Slater radial factor at the nucleus is 1 (also nonzero).
-/
theorem stoRadial_two_hasDerivAt_zero (ζ : ℝ) : HasDerivAt (stoRadial 2 ζ) 1 0 := by
  rw [stoRadial_two_eq]
  have hlin : HasDerivAt (fun r : ℝ => -ζ * r) (-ζ * 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_mul (-ζ)
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-ζ * r))
      (Real.exp (-ζ * 0) * (-ζ * 1)) 0 := hlin.exp
  have hmul : HasDerivAt (fun r : ℝ => r * Real.exp (-ζ * r))
      (1 * Real.exp (-ζ * 0) + (0 : ℝ) * (Real.exp (-ζ * 0) * (-ζ * 1))) 0 :=
    (hasDerivAt_id' (0 : ℝ)).mul hexp
  simpa using hmul

/--
【中文】3s Slater 径向因子等于 $r^2 e^{-\zeta r}$。

[English] The 3s Slater radial factor equals $r^2 e^{-\zeta r}$.
-/
theorem stoRadial_three_eq (ζ : ℝ) : stoRadial 3 ζ = fun r => r ^ 2 * Real.exp (-ζ * r) := by
  ext r
  simp [stoRadial]

/--
【中文】卡片给出的 3s 径向因子 $r^2e^{-\zeta r}$ 在核处斜率为 0。这是尖点结论的适用域边界：
卡片公式 $r^{n-1}e^{-\zeta r}$ 只在 $n=1,2$ 时在核处有非零径向斜率。

[English] The card's 3s radial factor $r^2e^{-\zeta r}$ has slope 0 at the nucleus. This is the
applicability boundary of the cusp statement: the card's formula $r^{n-1}e^{-\zeta r}$ has a nonzero
radial slope at the nucleus only for $n=1,2$.
-/
theorem deriv_stoRadial_three_zero (ζ : ℝ) : deriv (stoRadial 3 ζ) 0 = 0 := by
  rw [stoRadial_three_eq]
  have hlin : HasDerivAt (fun r : ℝ => -ζ * r) (-ζ * 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_mul (-ζ)
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-ζ * r))
      (Real.exp (-ζ * 0) * (-ζ * 1)) 0 := hlin.exp
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
    hasDerivAt_pow 2 0
  have hmul : HasDerivAt (fun r : ℝ => r ^ 2 * Real.exp (-ζ * r))
      (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * Real.exp (-ζ * 0) +
        (0 : ℝ) ^ 2 * (Real.exp (-ζ * 0) * (-ζ * 1))) 0 :=
    hsq.mul hexp
  simpa using hmul.deriv

/--
【中文】s 型 Gaussian 径向因子在核处的导数为 0：Gaussian 在核处是平的，没有尖点。

[English] The derivative of the s-type Gaussian radial factor at the nucleus is 0: the Gaussian is flat
there and has no cusp.
-/
theorem gtoRadial_hasDerivAt_zero (α : ℝ) : HasDerivAt (gtoRadial α) 0 0 := by
  unfold gtoRadial
  have hsq : HasDerivAt (fun r : ℝ => r ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) 0 :=
    hasDerivAt_pow 2 0
  have h : HasDerivAt (fun r : ℝ => -α * r ^ 2) (-α * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    hsq.const_mul (-α)
  have hexp : HasDerivAt (fun r : ℝ => Real.exp (-α * r ^ 2))
      (Real.exp (-α * (0 : ℝ) ^ 2) * (-α * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)))) 0 := h.exp
  simpa using hexp

/--
【中文】`deriv (gtoRadial α) 0 = 0`。

[English] `deriv (gtoRadial α) 0 = 0`.
-/
theorem deriv_gtoRadial_zero (α : ℝ) : deriv (gtoRadial α) 0 = 0 :=
  (gtoRadial_hasDerivAt_zero α).deriv

/--
【中文】平移后的一维 Gaussian 原初 $e^{-\alpha(x-A)^2}$ 在 $x$ 处的导数为
$-2\alpha(x-A)e^{-\alpha(x-A)^2}$。

[English] The derivative of the shifted one-dimensional Gaussian primitive $e^{-\alpha(x-A)^2}$ at $x$
is $-2\alpha(x-A)e^{-\alpha(x-A)^2}$.
-/
theorem gauss1D_shift_hasDerivAt (α A x : ℝ) :
    HasDerivAt (fun y : ℝ => gauss1D α (y - A))
      (-(2 * α * (x - A)) * Real.exp (-α * (x - A) ^ 2)) x := by
  unfold gauss1D
  have hsub : HasDerivAt (fun y : ℝ => y - A) 1 x := (hasDerivAt_id' x).sub_const A
  have hsq : HasDerivAt (fun y : ℝ => (y - A) ^ 2) ((2 : ℕ) * (x - A) ^ (2 - 1) * 1) x :=
    hsub.pow 2
  have h : HasDerivAt (fun y : ℝ => -α * (y - A) ^ 2)
      (-α * ((2 : ℕ) * (x - A) ^ (2 - 1) * 1)) x := hsq.const_mul (-α)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (-α * (y - A) ^ 2))
      (Real.exp (-α * (x - A) ^ 2) * (-α * ((2 : ℕ) * (x - A) ^ (2 - 1) * 1))) x := h.exp
  refine hexp.congr_deriv ?_
  rw [show ((2 : ℕ) - 1) = 1 from rfl]
  push_cast
  ring

/--
【中文】平移后的一维 Gaussian 原初在其中心 $A$ 处的导数为 0。

[English] The derivative of the shifted one-dimensional Gaussian primitive at its own center $A$ is 0.
-/
theorem gauss1D_shift_hasDerivAt_center (α A : ℝ) :
    HasDerivAt (fun y : ℝ => gauss1D α (y - A)) 0 A := by
  simpa using gauss1D_shift_hasDerivAt α A A

/--
【中文】一维收缩 Gaussian（任意多个原初、任意系数、任意指数）在其中心处的导数为 0。

[English] The derivative of a one-dimensional contracted Gaussian (any number of primitives, any
coefficients, any exponents) at its own center is 0.
-/
theorem contractedGauss1D_hasDerivAt_center (k : ℕ) (coef expo : Fin k → ℝ) (A : ℝ) :
    HasDerivAt (fun y : ℝ => contractedGauss1D k coef expo A y) 0 A := by
  unfold contractedGauss1D
  have h : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun y : ℝ => coef i * gauss1D (expo i) (y - A)) (coef i * 0) A := by
    intro i _
    exact (gauss1D_shift_hasDerivAt_center (expo i) A).const_mul (coef i)
  have hsum : HasDerivAt (fun y : ℝ => ∑ i, coef i * gauss1D (expo i) (y - A))
      (∑ i, coef i * 0) A := HasDerivAt.fun_sum h
  simpa using hsum

/--
【中文】`deriv (contractedGauss1D k coef expo A) A = 0`。

[English] `deriv (contractedGauss1D k coef expo A) A = 0`.
-/
theorem deriv_contractedGauss1D_center (k : ℕ) (coef expo : Fin k → ℝ) (A : ℝ) :
    deriv (fun y : ℝ => contractedGauss1D k coef expo A y) A = 0 :=
  (contractedGauss1D_hasDerivAt_center k coef expo A).deriv

/-! ## The cusp mismatch between a single GTO and an STO -/

/--
【中文】单个 GTO 无法重现 1s STO 在核处的斜率：对任意 Gaussian 指数 $\alpha$ 与任意归一化常数 $N$，
$N e^{-\alpha r^2}$ 在 $r=0$ 处的导数都不等于 1s Slater 径向因子 $e^{-\zeta r}$（$\zeta>0$）在 $r=0$
处的导数。这是卡片“单个GTO在核附近不能很好模仿STO”的精确形式；此处对 $N$ 不需要非零假设。

[English] A single GTO cannot reproduce the slope of a 1s STO at the nucleus: for any Gaussian exponent
$\alpha$ and any normalization constant $N$, the derivative of $N e^{-\alpha r^2}$ at $r=0$ differs from
the derivative of the 1s Slater radial factor $e^{-\zeta r}$ ($\zeta>0$) at $r=0$. This is the precise
form of the card's "a single GTO poorly mimics an STO near the nucleus"; no nonvanishing hypothesis on
$N$ is needed.
-/
theorem single_gto_cannot_match_sto_cusp (α N ζ : ℝ) (hζ : 0 < ζ) :
    deriv (fun r : ℝ => N * gtoRadial α r) 0 ≠ deriv (stoRadial 1 ζ) 0 := by
  have hg : deriv (fun r : ℝ => N * gtoRadial α r) 0 = 0 := by
    have h : HasDerivAt (fun r : ℝ => N * gtoRadial α r) (N * 0) 0 :=
      (gtoRadial_hasDerivAt_zero α).const_mul N
    simpa using h.deriv
  have hs : deriv (stoRadial 1 ζ) 0 = -ζ := deriv_stoRadial_one_zero ζ
  rw [hg, hs]
  intro h
  have hζ0 : ζ = 0 := by linarith
  exact absurd hζ0 hζ.ne'

/--
【中文】有限个以原子为中心的 s 型 Gaussian 的收缩组合同样无法重现 1s STO 在核处的斜率：对任意原初
个数 `k`、任意收缩系数与任意指数，收缩函数在中心 `A` 处的导数为 0，而 1s Slater 径向因子在核处的
导数为 $-\zeta\ne 0$。注意此处对收缩系数不需要任何非零假设。

[English] A finite contracted combination of atom-centered s-type Gaussians cannot reproduce the slope of
a 1s STO at the nucleus either: for any number `k` of primitives, any contraction coefficients and any
exponents, the derivative of the contracted function at its center `A` is 0, while the derivative of the
1s Slater radial factor at the nucleus is $-\zeta\ne 0$. No nonvanishing hypothesis on the coefficients
is needed here.
-/
theorem contracted_s_gto_cannot_match_sto_cusp (k : ℕ) (coef expo : Fin k → ℝ) (A ζ : ℝ)
    (hζ : 0 < ζ) :
    deriv (fun x : ℝ => contractedGauss1D k coef expo A x) A ≠ deriv (stoRadial 1 ζ) 0 := by
  rw [deriv_contractedGauss1D_center, deriv_stoRadial_one_zero]
  intro h
  have hζ0 : ζ = 0 := by linarith
  exact absurd hζ0 hζ.ne'

/-! ## Gaussian product theorem and the closed-form overlap integral -/

/--
【中文】Gaussian 乘积定理：两个一维 Gaussian 原初的乘积仍是一个 Gaussian，其指数为 $\alpha+\beta$、
中心为 $(\alpha A+\beta B)/(\alpha+\beta)$，前置因子为
$\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$。这是 GTO 积分可解析求值的基础。

[English] Gaussian product theorem: the product of two one-dimensional Gaussian primitives is again a
Gaussian, with exponent $\alpha+\beta$, center $(\alpha A+\beta B)/(\alpha+\beta)$ and prefactor
$\exp(-\alpha\beta(A-B)^2/(\alpha+\beta))$. This is the basis of the analytic evaluation of GTO
integrals.
-/
theorem gauss1D_product_eq (α β A B x : ℝ) (h : α + β ≠ 0) :
    gauss1D α (x - A) * gauss1D β (x - B) =
      Real.exp (-(α * β / (α + β)) * (A - B) ^ 2) *
        gauss1D (α + β) (x - (α * A + β * B) / (α + β)) := by
  unfold gauss1D
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/--
【中文】一维 Gaussian 原初的积分有闭式 $\int_{\mathbb R}e^{-\alpha x^2}dx=\sqrt{\pi/\alpha}$。

[English] The integral of a one-dimensional Gaussian primitive has the closed form
$\int_{\mathbb R}e^{-\alpha x^2}dx=\sqrt{\pi/\alpha}$.
-/
theorem gauss1D_integral (α : ℝ) : ∫ x : ℝ, gauss1D α x = Real.sqrt (Real.pi / α) :=
  integral_gaussian α

/--
【中文】两个 s 型 GTO（中心 $A$、$B$，指数 $\alpha>0$、$\beta>0$）的重叠积分可解析求值：
$$\int_{\mathbb R}e^{-\alpha(x-A)^2}e^{-\beta(x-B)^2}dx
=\sqrt{\frac{\pi}{\alpha+\beta}}\exp\!\left(-\frac{\alpha\beta}{\alpha+\beta}(A-B)^2\right).$$
这是卡片“GTO 便于解析计算标准分子单电子积分”的代表性实例（一维 s 型重叠积分）。

[English] The overlap integral of two s-type GTOs (centers $A$, $B$, exponents $\alpha>0$, $\beta>0$) can be
evaluated analytically:
$$\int_{\mathbb R}e^{-\alpha(x-A)^2}e^{-\beta(x-B)^2}dx
=\sqrt{\frac{\pi}{\alpha+\beta}}\exp\!\left(-\frac{\alpha\beta}{\alpha+\beta}(A-B)^2\right).$$
This is the representative instance (one-dimensional s-type overlap integral) of the card's statement
that GTOs permit analytical evaluation of the standard molecular one-electron integrals.
-/
theorem gauss1D_overlap_integral (α β A B : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x : ℝ, gauss1D α (x - A) * gauss1D β (x - B) =
      Real.sqrt (Real.pi / (α + β)) * Real.exp (-(α * β / (α + β)) * (A - B) ^ 2) := by
  have h : α + β ≠ 0 := by linarith
  have hprod : ∀ x : ℝ, gauss1D α (x - A) * gauss1D β (x - B) =
      Real.exp (-(α * β / (α + β)) * (A - B) ^ 2) *
        gauss1D (α + β) (x - (α * A + β * B) / (α + β)) :=
    fun x => gauss1D_product_eq α β A B x h
  simp_rw [hprod]
  rw [MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_sub_right_eq_self]
  unfold gauss1D
  rw [integral_gaussian]
  ring

/-! ## Atom-centered s-type GTOs are radial -/

/--
【中文】以原子核 `A` 为中心的 s 型 GTO（$l=m=n=0$）等于其径向因子在电子–核距离 `dist3 A r` 处的取值
乘以归一化常数；这说明 `gtoRadial` / `gauss1D` 上的定理确实描述了以原子为中心的笛卡尔 GTO。

[English] An s-type GTO ($l=m=n=0$) centered on the nucleus `A` equals its radial factor evaluated at the
electron–nucleus distance `dist3 A r`, times the normalization constant; this shows that the theorems on
`gtoRadial` / `gauss1D` really describe the atom-centered Cartesian GTO.
-/
theorem gtoCentered_s_eq_radial (A : Vec3) (N α : ℝ) (r : Vec3) :
    gtoCentered A N α 0 0 0 r = N * gtoRadial α (dist3 A r) := by
  have hS : 0 ≤ (r 0 - A 0) ^ 2 + (r 1 - A 1) ^ 2 + (r 2 - A 2) ^ 2 := by positivity
  unfold gtoCentered gto gtoRadial dist3
  simp only [pow_zero, mul_one]
  rw [Real.sq_sqrt hS]

/--
【中文】s 型 GTO 在其中心（原子核）处的取值为归一化常数 $N$。

[English] The value of an s-type GTO at its own center (the nucleus) is the normalization constant $N$.
-/
theorem gtoCentered_s_at_center (A : Vec3) (N α : ℝ) : gtoCentered A N α 0 0 0 A = N := by
  unfold gtoCentered gto
  simp

end BASIS
