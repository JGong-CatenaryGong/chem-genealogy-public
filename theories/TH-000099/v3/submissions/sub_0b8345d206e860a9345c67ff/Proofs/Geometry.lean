/-
  Theory TH-000099 — KAPPA2 — Förster Orientation Factor and Isotropic Average
  （Förster取向因子及各向同性平均）
  Proofs/Geometry.lean — 取向因子的内积代数 / inner-product algebra of the orientation factor

  【中文】本模块在任意实内积空间 `E` 上证明卡片前三句（只涉及 $\kappa$ 的代数与 Cauchy–Schwarz
  不等式）：
  * `kappa_eq_inner`：把 $\kappa$ 写成单个内积 $\kappa=\hat\mu_D\cdot a$，其中
    $a=\hat\mu_A-3(\hat\mu_A\cdot\hat R)\hat R$；
  * `norm_axial_sq`：$\Vert a\Vert^2=1+3(\hat\mu_A\cdot\hat R)^2$（再用一次 Cauchy–Schwarz 得 $\le4$）；
  * `kappa_sq_le_four`：$\kappa^2\le4$（下界 $\kappa^2\ge0$ 是 `kappa_sq_nonneg`）；
  * `kappa_collinear_sq`：两偶极均与 $\hat R$ 共线时 $\kappa^2=4$（上界可达）；
  * `kappa_eq_zero_of_orthogonal`：$\hat\mu_D\perp\hat\mu_A$ 且 $\hat\mu_A\perp\hat R$ 时 $\kappa=0$；
  * `axis`：`Dir` 中的标准正交基，给出正交零点的具体见证。

  [English] This module proves the first three sentences of the card (only the algebra of
  $\kappa$ and the Cauchy–Schwarz inequality are needed) over an arbitrary real inner product
  space `E`:
  * `kappa_eq_inner`: writes $\kappa$ as a single inner product $\kappa=\hat\mu_D\cdot a$ with
    $a=\hat\mu_A-3(\hat\mu_A\cdot\hat R)\hat R$;
  * `norm_axial_sq`: $\Vert a\Vert^2=1+3(\hat\mu_A\cdot\hat R)^2$ (Cauchy–Schwarz once more gives
    $\le4$);
  * `kappa_sq_le_four`: $\kappa^2\le4$ (the lower bound $\kappa^2\ge0$ is `kappa_sq_nonneg`);
  * `kappa_collinear_sq`: $\kappa^2=4$ when both dipoles are collinear with $\hat R$ (the upper
    bound is attained);
  * `kappa_eq_zero_of_orthogonal`: $\kappa=0$ when $\hat\mu_D\perp\hat\mu_A$ and
    $\hat\mu_A\perp\hat R$;
  * `axis`: the standard orthonormal basis of `Dir`, giving a concrete witness of the zero.
-/
import Definitions

open MeasureTheory Set Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Kappa2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Bounds

/-- 【中文】$\kappa$ 关于其三个矢量变元连续（`fun_prop` 可用的连续性引理）。

[English] $\kappa$ is continuous in its three vector arguments (a continuity lemma usable by
`fun_prop`). -/
@[fun_prop] theorem continuous_kappa {ι : Type*} [TopologicalSpace ι] {f g h : ι → E}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => kappa (f x) (g x) (h x) := by
  unfold kappa
  fun_prop

/-- 【中文】单位矢量的自内积为 1。

[English] The inner product of a unit vector with itself is 1. -/
theorem inner_self_eq_one {x : E} (hx : ‖x‖ = 1) : ⟪x, x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hx]; norm_num

/-- 【中文】$\kappa$ 可以写成单个内积：$\kappa=\hat\mu_D\cdot a$，其中
$a=\hat\mu_A-3(\hat\mu_A\cdot\hat R)\hat R$ 是受体偶极扣除沿 $\hat R$ 分量的三倍。

[English] $\kappa$ can be written as a single inner product: $\kappa=\hat\mu_D\cdot a$, where
$a=\hat\mu_A-3(\hat\mu_A\cdot\hat R)\hat R$ is the acceptor dipole minus three times its
component along $\hat R$. -/
theorem kappa_eq_inner (μD μA R : E) :
    kappa μD μA R = ⟪μD, μA - (3 * ⟪μA, R⟫) • R⟫ := by
  simp only [kappa, inner_sub_right, real_inner_smul_right]
  ring

/-- 【中文】$\kappa$ 关于给体、受体偶极对称：$\kappa(\hat\mu_D,\hat\mu_A,\hat R)=\kappa(\hat\mu_A,\hat\mu_D,\hat R)$。

[English] $\kappa$ is symmetric in the donor and acceptor dipoles:
$\kappa(\hat\mu_D,\hat\mu_A,\hat R)=\kappa(\hat\mu_A,\hat\mu_D,\hat R)$. -/
theorem kappa_symm (μD μA R : E) : kappa μD μA R = kappa μA μD R := by
  simp only [kappa]
  rw [real_inner_comm μD μA]
  ring

/-- 【中文】矢量 $a=\hat\mu_A-3(\hat\mu_A\cdot\hat R)\hat R$ 的范数平方：
$\Vert a\Vert^2=1+3(\hat\mu_A\cdot\hat R)^2$（要求 $\hat\mu_A$、$\hat R$ 为单位矢量）。

[English] The squared norm of $a=\hat\mu_A-3(\hat\mu_A\cdot\hat R)\hat R$:
$\Vert a\Vert^2=1+3(\hat\mu_A\cdot\hat R)^2$ (for unit vectors $\hat\mu_A$, $\hat R$). -/
theorem norm_axial_sq (μA R : E) (hμA : ‖μA‖ = 1) (hR : ‖R‖ = 1) :
    ‖μA - (3 * ⟪μA, R⟫) • R‖ ^ 2 = 1 + 3 * ⟪μA, R⟫ ^ 2 := by
  have h1 : ‖μA - (3 * ⟪μA, R⟫) • R‖ ^ 2 =
      ⟪μA - (3 * ⟪μA, R⟫) • R, μA - (3 * ⟪μA, R⟫) • R⟫ := (real_inner_self_eq_norm_sq _).symm
  rw [h1]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm R μA]
  rw [inner_self_eq_one hμA, inner_self_eq_one hR]
  ring

/-- 【中文】取向因子的精确上界：对单位矢量 $\hat\mu_D$、$\hat\mu_A$、$\hat R$ 有
$\kappa^2\le4$。证明：$\kappa=\hat\mu_D\cdot a$，由 Cauchy–Schwarz 得
$|\kappa|\le\Vert a\Vert$，而 $\Vert a\Vert^2=1+3(\hat\mu_A\cdot\hat R)^2\le4$（再次使用
Cauchy–Schwarz 得 $|\hat\mu_A\cdot\hat R|\le1$）。

[English] The exact upper bound of the orientation factor: for unit vectors $\hat\mu_D$,
$\hat\mu_A$, $\hat R$ one has $\kappa^2\le4$. Proof: $\kappa=\hat\mu_D\cdot a$, so Cauchy–Schwarz
gives $|\kappa|\le\Vert a\Vert$, while $\Vert a\Vert^2=1+3(\hat\mu_A\cdot\hat R)^2\le4$ (using
Cauchy–Schwarz again, $|\hat\mu_A\cdot\hat R|\le1$). -/
theorem kappa_sq_le_four (μD μA R : E) (hμD : ‖μD‖ = 1) (hμA : ‖μA‖ = 1) (hR : ‖R‖ = 1) :
    kappa μD μA R ^ 2 ≤ 4 := by
  have hcs1 := abs_le.mp (abs_real_inner_le_norm μD (μA - (3 * ⟪μA, R⟫) • R))
  have hcs2 := abs_le.mp (abs_real_inner_le_norm μA R)
  have hn := norm_axial_sq μA R hμA hR
  rw [hμD] at hcs1
  rw [hμA, hR] at hcs2
  simp only [one_mul, mul_one] at hcs1 hcs2
  have habs : |kappa μD μA R| ≤ ‖μA - (3 * ⟪μA, R⟫) • R‖ := by
    rw [kappa_eq_inner]
    exact abs_le.mpr ⟨hcs1.1, hcs1.2⟩
  have h4 : ‖μA - (3 * ⟪μA, R⟫) • R‖ ^ 2 ≤ 4 := by
    rw [hn]
    nlinarith
  calc kappa μD μA R ^ 2 = |kappa μD μA R| ^ 2 := by rw [sq_abs]
    _ ≤ ‖μA - (3 * ⟪μA, R⟫) • R‖ ^ 2 := by gcongr
    _ ≤ 4 := h4

/-- 【中文】取向因子的下界：$\kappa^2\ge0$（实数平方非负）。

[English] The lower bound of the orientation factor: $\kappa^2\ge0$ (a real square is
nonnegative). -/
theorem kappa_sq_nonneg (μD μA R : E) : 0 ≤ kappa μD μA R ^ 2 :=
  sq_nonneg _

end Bounds

section Collinear

/-- 【中文】两偶极均与 $\hat R$ 共线时 $\kappa=-2ab$，其中 $\hat\mu_D=a\hat R$、
$\hat\mu_A=b\hat R$。

[English] When both dipoles are collinear with $\hat R$, $\kappa=-2ab$, where
$\hat\mu_D=a\hat R$ and $\hat\mu_A=b\hat R$. -/
theorem kappa_collinear (R : E) (hR : ‖R‖ = 1) (a b : ℝ) :
    kappa (a • R) (b • R) R = -2 * a * b := by
  simp only [kappa, real_inner_smul_right, real_inner_smul_left, inner_self_eq_one hR]
  ring

/-- 【中文】上界可达：若 $\hat\mu_D=a\hat R$、$\hat\mu_A=b\hat R$ 且 $a^2=b^2=1$（即两者都是
与 $\hat R$ 共线的单位矢量，方向可同可反），则 $\kappa^2=4$。

[English] The upper bound is attained: if $\hat\mu_D=a\hat R$, $\hat\mu_A=b\hat R$ with
$a^2=b^2=1$ (both unit vectors collinear with $\hat R$, in either direction), then $\kappa^2=4$. -/
theorem kappa_collinear_sq (R : E) (hR : ‖R‖ = 1) (a b : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    kappa (a • R) (b • R) R ^ 2 = 4 := by
  rw [kappa_collinear R hR]
  nlinarith

/-- 【中文】两偶极都取 $\hat R$ 本身时 $\kappa=-2$。

[English] With both dipoles equal to $\hat R$ itself, $\kappa=-2$. -/
theorem kappa_self (R : E) (hR : ‖R‖ = 1) : kappa R R R = -2 := by
  have h := kappa_collinear R hR 1 1
  norm_num at h
  simpa using h

/-- 【中文】两偶极都取 $\hat R$ 本身时 $\kappa^2=4$（上界可达的最简见证）。

[English] With both dipoles equal to $\hat R$ itself, $\kappa^2=4$ (the simplest witness that the
upper bound is attained). -/
theorem kappa_self_sq (R : E) (hR : ‖R‖ = 1) : kappa R R R ^ 2 = 4 := by
  rw [kappa_self R hR]
  norm_num

end Collinear

section Orthogonal

/-- 【中文】零点：若 $\hat\mu_D\perp\hat\mu_A$（两偶极正交）且 $\hat\mu_A\perp\hat R$
（受体偶极垂直于连线轴），则 $\kappa=0$。

[English] Zero: if $\hat\mu_D\perp\hat\mu_A$ (the two dipoles are orthogonal) and
$\hat\mu_A\perp\hat R$ (the acceptor dipole is perpendicular to the separation axis), then
$\kappa=0$. -/
theorem kappa_eq_zero_of_orthogonal (μD μA R : E) (h1 : ⟪μD, μA⟫ = 0) (h2 : ⟪μA, R⟫ = 0) :
    kappa μD μA R = 0 := by
  simp [kappa, h1, h2]

/-- 【中文】零点：若 $\hat\mu_D\perp\hat\mu_A$ 且 $\hat\mu_D\perp\hat R$，则 $\kappa=0$。

[English] Zero: if $\hat\mu_D\perp\hat\mu_A$ and $\hat\mu_D\perp\hat R$, then $\kappa=0$. -/
theorem kappa_eq_zero_of_orthogonal' (μD μA R : E) (h1 : ⟪μD, μA⟫ = 0) (h2 : ⟪μD, R⟫ = 0) :
    kappa μD μA R = 0 := by
  simp [kappa, h1, h2]

/-- 【中文】`Dir` 中的第 `i` 个标准单位矢量 $e_i$（`EuclideanSpace.single i 1`）。

[English] The `i`-th standard unit vector $e_i$ of `Dir` (`EuclideanSpace.single i 1`). -/
noncomputable def axis (i : Fin 3) : Dir := EuclideanSpace.single i (1 : ℝ)

theorem axis_norm (i : Fin 3) : ‖axis i‖ = 1 := by
  simp [axis]

theorem axis_apply (i j : Fin 3) : (axis i : Dir) j = if j = i then 1 else 0 := by
  simp [axis]

/-- 【中文】标准基的正交性：$\langle e_i,e_j\rangle=\delta_{ij}$。

[English] Orthonormality of the standard basis: $\langle e_i,e_j\rangle=\delta_{ij}$. -/
theorem axis_inner (i j : Fin 3) : ⟪(axis i : Dir), (axis j : Dir)⟫ = if i = j then 1 else 0 := by
  simp only [axis, EuclideanSpace.inner_single_left, PiLp.single_apply]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- 【中文】$\langle e_i,e_i\rangle=1$。

[English] $\langle e_i,e_i\rangle=1$. -/
theorem axis_inner_self (i : Fin 3) : ⟪(axis i : Dir), (axis i : Dir)⟫ = 1 := by
  rw [axis_inner]
  simp

/-- 【中文】$i\ne j$ 时 $\langle e_i,e_j\rangle=0$。

[English] $\langle e_i,e_j\rangle=0$ when $i\ne j$. -/
theorem axis_inner_of_ne {i j : Fin 3} (h : i ≠ j) : ⟪(axis i : Dir), (axis j : Dir)⟫ = 0 := by
  rw [axis_inner]
  simp [h]

/-- 【中文】正交零点的具体见证：三个互相垂直的单位方向
$\hat\mu_D=e_0$、$\hat\mu_A=e_1$、$\hat R=e_2$ 给出 $\kappa=0$。

[English] A concrete witness of the orthogonal zero: three mutually perpendicular unit
directions $\hat\mu_D=e_0$, $\hat\mu_A=e_1$, $\hat R=e_2$ give $\kappa=0$. -/
theorem kappa_axis_zero : kappa (axis 0) (axis 1) (axis 2) = 0 := by
  rw [kappa, axis_inner_of_ne (by decide), axis_inner_of_ne (by decide),
    axis_inner_of_ne (by decide)]
  norm_num

/-- 【中文】共线上界的具体见证：$\hat\mu_D=\hat\mu_A=\hat R=e_2$ 给出 $\kappa^2=4$。

[English] A concrete witness of the collinear upper bound: $\hat\mu_D=\hat\mu_A=\hat R=e_2$
gives $\kappa^2=4$. -/
theorem kappa_axis_collinear_sq : kappa (axis 2) (axis 2) (axis 2) ^ 2 = 4 :=
  kappa_self_sq _ (axis_norm 2)

end Orthogonal

end Kappa2
