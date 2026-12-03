import Definitions

/-!
# 抛物线势垒的代数性质 / Algebraic properties of the parabolic barrier

【中文】本模块证明 $B(x)=(\\lambda-x)^2/(4\\lambda)$（$\\lambda>0$）的下列性质：
非负、零点唯一、正性判别、关于 $x=\\lambda$ 的对称性，以及在 $(-\\infty,\\lambda]$ 上严格递减、
在 $[\\lambda,\\infty)$ 上严格递增。这些性质直接对应卡片描述中“速率在无活化区达到极大，并在能隙
过小或过大时下降”的几何形状。

[English] This module proves the following properties of $B(x)=(\\lambda-x)^2/(4\\lambda)$ for
$\\lambda>0$: nonnegativity, unique zero, positivity criterion, symmetry about $x=\\lambda$,
strict decrease on $(-\\infty,\\lambda]$ and strict increase on $[\\lambda,\\infty)$. These are the
geometric facts behind the card description “the rate has a maximum near the activation-free
region and decreases when the gap is either too small or too large”.
-/

namespace EnergyGapLaw

/-- 【中文】$4\\lambda>0$（$\\lambda>0$）。
[English] $4\\lambda>0$ for $\\lambda>0$. -/
theorem four_mul_pos {lam : ℝ} (hlam : 0 < lam) : 0 < 4 * lam :=
  mul_pos (by norm_num) hlam

/-- 【中文】势垒非负：$B(x)\\ge 0$。
[English] The barrier is nonnegative: $B(x)\\ge 0$. -/
theorem barrier_nonneg {lam : ℝ} (hlam : 0 < lam) (x : ℝ) : 0 ≤ barrier lam x := by
  unfold barrier
  exact div_nonneg (sq_nonneg (lam - x)) (four_mul_pos hlam).le

/-- 【中文】势垒为零当且仅当能量隙等于重组能：$B(x)=0\\iff x=\\lambda$。
[English] The barrier vanishes exactly when the energy gap equals the reorganization energy:
$B(x)=0\\iff x=\\lambda$. -/
theorem barrier_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    barrier lam x = 0 ↔ x = lam := by
  unfold barrier
  rw [div_eq_zero_iff]
  constructor
  · rintro (hnum | hden)
    · have hzero : lam - x = 0 := sq_eq_zero_iff.mp hnum
      linarith
    · have : 4 * lam = 0 := hden
      nlinarith
  · intro hx
    left
    rw [hx]
    ring

/-- 【中文】势垒为正当且仅当能量隙不等于重组能：$0<B(x)\\iff x\\ne\\lambda$。
[English] The barrier is positive exactly when the gap differs from the reorganization energy:
$0<B(x)\\iff x\\ne\\lambda$. -/
theorem barrier_pos_iff {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    0 < barrier lam x ↔ x ≠ lam := by
  constructor
  · intro h hx
    have hzero : barrier lam x = 0 := (barrier_eq_zero_iff hlam x).mpr hx
    linarith
  · intro hx
    have hne : barrier lam x ≠ 0 :=
      fun hzero => hx ((barrier_eq_zero_iff hlam x).mp hzero)
    exact lt_of_le_of_ne (barrier_nonneg hlam x) hne.symm

/-- 【中文】势垒关于 $x=\\lambda$ 对称：$B(\\lambda-d)=B(\\lambda+d)$。
[English] The barrier is symmetric about $x=\\lambda$: $B(\\lambda-d)=B(\\lambda+d)$. -/
theorem barrier_symm (lam d : ℝ) :
    barrier lam (lam - d) = barrier lam (lam + d) := by
  unfold barrier
  ring

/-- 【中文】势垒在 $x=2\\lambda$ 处的反射不变性：$B(2\\lambda-x)=B(x)$。
[English] Reflection invariance of the barrier about $x=\\lambda$: $B(2\\lambda-x)=B(x)$. -/
theorem barrier_reflect (lam x : ℝ) :
    barrier lam (2 * lam - x) = barrier lam x := by
  unfold barrier
  ring

/-- 【中文】$B$ 在 $(-\\infty,\\lambda]$ 上严格递减。
[English] $B$ is strictly decreasing on $(-\\infty,\\lambda]$. -/
theorem barrier_strictAntiOn_Iic {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (barrier lam) (Set.Iic lam) := by
  intro x hx y hy hxy
  have hxle : x ≤ lam := hx
  have hyle : y ≤ lam := hy
  have h1 : 0 ≤ lam - y := by linarith
  have h2 : lam - y < lam - x := by linarith
  have hs : (lam - y) ^ 2 < (lam - x) ^ 2 :=
    pow_lt_pow_left₀ h2 h1 (by norm_num)
  unfold barrier
  exact (div_lt_div_iff_of_pos_right (four_mul_pos hlam)).mpr hs

/-- 【中文】$B$ 在 $[\\lambda,\\infty)$ 上严格递增。
[English] $B$ is strictly increasing on $[\\lambda,\\infty)$. -/
theorem barrier_strictMonoOn_Ici {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (barrier lam) (Set.Ici lam) := by
  intro x hx y hy hxy
  have hxle : lam ≤ x := hx
  have hyle : lam ≤ y := hy
  have h1 : 0 ≤ x - lam := by linarith
  have h2 : x - lam < y - lam := by linarith
  have hs : (x - lam) ^ 2 < (y - lam) ^ 2 :=
    pow_lt_pow_left₀ h2 h1 (by norm_num)
  have hx' : (lam - x) ^ 2 = (x - lam) ^ 2 := by ring
  have hy' : (lam - y) ^ 2 = (y - lam) ^ 2 := by ring
  unfold barrier
  rw [hx', hy']
  exact (div_lt_div_iff_of_pos_right (four_mul_pos hlam)).mpr hs

end EnergyGapLaw
