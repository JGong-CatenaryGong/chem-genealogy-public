import Proofs

/-!
# 陈述层：能隙定律的 Lean 定理 / Statement layer: the energy-gap law as Lean theorems

【中文】本模块是面向关系分析的公开接口。主定理 `energyGapLaw` 逐条对应卡片陈述：
1. 速率公式 $k(x)=A\\exp\\!\\bigl(-(\\lambda-x)^2/(4\\lambda k_B T)\\bigr)$；
2. 对数恒等式 $\\ln k(x)=\\ln A-(\\lambda-x)^2/(4\\lambda k_B T)$；
3. 正性 $k(x)>0$；
4. 上界 $k(x)\\le A$；
5. 等号条件 $k(x)=A\\iff x=\\lambda$（无活化区）；
6. 严格性 $x\\ne\\lambda\\Rightarrow k(x)<A$；
7. $k$ 在 $(-\\infty,\\lambda]$ 上严格递增；
8. $k$ 在 $[\\lambda,\\infty)$ 上严格递减（能隙过大或过小都使速率下降）；
9. 对称性 $k(\\lambda-d)=k(\\lambda+d)$。

`energyGapLaw_explicit` 把主定理解包为只含四个实数和四条正性假设的形式，说明结构
`EnergyGapInterface` 没有携带卡片之外的假设。

[English] This module is the public interface for relation analysis. The primary theorem
`energyGapLaw` mirrors the card statement item by item:
1. the rate formula $k(x)=A\\exp\\!\\bigl(-(\\lambda-x)^2/(4\\lambda k_B T)\\bigr)$;
2. the logarithmic identity $\\ln k(x)=\\ln A-(\\lambda-x)^2/(4\\lambda k_B T)$;
3. positivity $k(x)>0$;
4. the upper bound $k(x)\\le A$;
5. the equality condition $k(x)=A\\iff x=\\lambda$ (activation-free region);
6. strictness $x\\ne\\lambda\\Rightarrow k(x)<A$;
7. $k$ is strictly increasing on $(-\\infty,\\lambda]$;
8. $k$ is strictly decreasing on $[\\lambda,\\infty)$ (a gap that is too large or too small lowers
   the rate);
9. symmetry $k(\\lambda-d)=k(\\lambda+d)$.

`energyGapLaw_explicit` unpacks the primary theorem into a form with only four real numbers and
four positivity hypotheses, showing that the structure `EnergyGapInterface` carries no assumption
beyond the card.
-/

namespace EnergyGapLaw

/--
【中文】**主定理（能隙定律，经典强耦合 / Marcus 极限）。** 设前因子 $A>0$、重组能
$\\lambda>0$、Boltzmann 常数 $k_B>0$、温度 $T>0$，速率
$k(x)=A\\exp\\!\\bigl(-(\\lambda-x)^2/(4\\lambda k_B T)\\bigr)$。则：
$k(x)>0$；$\\ln k(x)=\\ln A-(\\lambda-x)^2/(4\\lambda k_B T)$；$k(x)\\le A$，且等号当且仅当
$x=\\lambda$；$x\\ne\\lambda$ 时 $k(x)<A$；$k$ 在 $(-\\infty,\\lambda]$ 上严格递增、在
$[\\lambda,\\infty)$ 上严格递减；并且 $k(\\lambda-d)=k(\\lambda+d)$。

[English] **Primary theorem (energy-gap law, classical strong-coupling / Marcus limit).** Let the
prefactor be $A>0$, the reorganization energy $\\lambda>0$, the Boltzmann constant $k_B>0$ and the
temperature $T>0$, with rate
$k(x)=A\\exp\\!\\bigl(-(\\lambda-x)^2/(4\\lambda k_B T)\\bigr)$. Then:
$k(x)>0$; $\\ln k(x)=\\ln A-(\\lambda-x)^2/(4\\lambda k_B T)$; $k(x)\\le A$, with equality if and
only if $x=\\lambda$; $k(x)<A$ for $x\\ne\\lambda$; $k$ is strictly increasing on
$(-\\infty,\\lambda]$ and strictly decreasing on $[\\lambda,\\infty)$; and
$k(\\lambda-d)=k(\\lambda+d)$.
-/
theorem energyGapLaw (M : EnergyGapInterface) :
    (∀ x : ℝ, M.rate x = M.A * Real.exp (-(barrier M.lam x / (M.kB * M.T)))) ∧
    (∀ x : ℝ, Real.log (M.rate x) =
      Real.log M.A - barrier M.lam x / (M.kB * M.T)) ∧
    (∀ x : ℝ, 0 < M.rate x) ∧
    (∀ x : ℝ, M.rate x ≤ M.A) ∧
    (∀ x : ℝ, M.rate x = M.A ↔ x = M.lam) ∧
    (∀ x : ℝ, x ≠ M.lam → M.rate x < M.A) ∧
    StrictMonoOn M.rate (Set.Iic M.lam) ∧
    StrictAntiOn M.rate (Set.Ici M.lam) ∧
    (∀ d : ℝ, M.rate (M.lam - d) = M.rate (M.lam + d)) :=
  ⟨fun x => M.rate_def x,
   fun x => M.log_rate_eq x,
   fun x => M.rate_pos x,
   fun x => M.rate_le_prefactor x,
   fun x => M.rate_eq_prefactor_iff x,
   fun _ hx => M.rate_lt_prefactor_of_ne hx,
   M.rate_strictMonoOn_Iic,
   M.rate_strictAntiOn_Ici,
   fun d => M.rate_symm d⟩

/--
【中文】**解包形式。** 主定理只依赖四个实数与四条正性假设；`EnergyGapInterface` 的结构字段就是
这些数据与证明，没有额外假设。该定理把主定理直接写成无结构形式。

[English] **Unpacked form.** The primary theorem depends only on four real numbers and four
positivity hypotheses; the structure fields of `EnergyGapInterface` are exactly this data and its
proofs, with no extra assumption. This theorem states the primary result directly without the
structure.
-/
theorem energyGapLaw_explicit (A lam kB T : ℝ) (hA : 0 < A) (hlam : 0 < lam)
    (hkB : 0 < kB) (hT : 0 < T) :
    (∀ x : ℝ, rateOf A lam kB T x =
      A * Real.exp (-(barrier lam x / (kB * T)))) ∧
    (∀ x : ℝ, Real.log (rateOf A lam kB T x) =
      Real.log A - barrier lam x / (kB * T)) ∧
    (∀ x : ℝ, 0 < rateOf A lam kB T x) ∧
    (∀ x : ℝ, rateOf A lam kB T x ≤ A) ∧
    (∀ x : ℝ, rateOf A lam kB T x = A ↔ x = lam) ∧
    (∀ x : ℝ, x ≠ lam → rateOf A lam kB T x < A) ∧
    StrictMonoOn (rateOf A lam kB T) (Set.Iic lam) ∧
    StrictAntiOn (rateOf A lam kB T) (Set.Ici lam) ∧
    (∀ d : ℝ, rateOf A lam kB T (lam - d) = rateOf A lam kB T (lam + d)) := by
  let M : EnergyGapInterface := {
    A := A
    A_pos := hA
    lam := lam
    lam_pos := hlam
    kB := kB
    kB_pos := hkB
    T := T
    T_pos := hT }
  exact energyGapLaw M

/-- 【中文】单位参数接口：$A=\\lambda=k_B=T=1$，用于非空性/非平凡性见证。
[English] Unit-parameter interface: $A=\\lambda=k_B=T=1$, used as a non-vacuity/non-triviality
witness. -/
noncomputable def unitInterface : EnergyGapInterface where
  A := 1
  A_pos := one_pos
  lam := 1
  lam_pos := one_pos
  kB := 1
  kB_pos := one_pos
  T := 1
  T_pos := one_pos

/-- 【中文】主定理在单位参数模型上的实例（正性、上界与等号条件），说明假设类非空。
[English] The primary theorem instantiated on the unit-parameter model (positivity, upper bound
and equality condition), showing that its hypothesis class is nonempty. -/
theorem energyGapLaw_unit :
    (∀ x : ℝ, 0 < unitInterface.rate x) ∧
    (∀ x : ℝ, unitInterface.rate x ≤ unitInterface.A) ∧
    (∀ x : ℝ, unitInterface.rate x = unitInterface.A ↔ x = unitInterface.lam) := by
  have h := energyGapLaw unitInterface
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- 【中文】kernel 接口：`toRateLaw` 的速率字段与卡片的无结构速率一致。
[English] Kernel interface: the `rate` field of `toRateLaw` agrees with the card's structure-free
rate. -/
theorem energyGapLaw_toRateLaw (M : EnergyGapInterface) (x : ℝ) :
    M.toRateLaw.rate x = rateOf M.A M.lam M.kB M.T x := by
  rw [EnergyGapInterface.toRateLaw_rate]
  exact EnergyGapInterface.rate_eq_rateOf M x

/-- 【中文】kernel `RateLaw` 上的速率为正（由主定理的正性分量与接口一致性得到）。
[English] The rate viewed through the kernel `RateLaw` is positive (from the positivity component
of the primary theorem and the interface agreement). -/
theorem energyGapLaw_toRateLaw_pos (M : EnergyGapInterface) (x : ℝ) :
    0 < M.toRateLaw.rate x := by
  rw [energyGapLaw_toRateLaw]
  exact M.rate_pos x

end EnergyGapLaw
