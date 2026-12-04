import Statements

/-!
  Theory TH-000097 — Multiexponential Decay Lifetime Moments and Ordering
  (多指数衰减的寿命矩与次序关系)
  Root module of the formalization artifact. / 形式化工件的根模块。

  Theory Card (statement_en): Let $I(t)=\sum_{i=1}^{N}a_ie^{-t/\tau_i}$ with $a_i\ge0$,
  $\tau_i>0$, and $A=\sum_ia_i>0$. Define $\tau_A=A^{-1}\sum_ia_i\tau_i$ and
  $\tau_I=\int_0^\infty tI(t)dt/\int_0^\infty I(t)dt$. Direct integration gives
  $\int_0^\infty I(t)dt=\sum_ia_i\tau_i$, $\int_0^\infty tI(t)dt=\sum_ia_i\tau_i^2$, and
  $\tau_I=\sum_ia_i\tau_i^2/\sum_ja_j\tau_j$. By the weighted Cauchy–Schwarz inequality,
  $\tau_I\ge\tau_A$, because their difference is the nonnegative variance of the lifetimes under
  weights $a_i/A$ divided by $\sum_ia_i\tau_i/A$. Equality holds iff every component with $a_i>0$
  has the same $\tau_i$. These formulas assume no additional background or instrument convolution.

  理论卡（statement_zh）：令$I(t)=\sum_{i=1}^{N}a_ie^{-t/\tau_i}$，其中$a_i\ge0$、$\tau_i>0$且
  $A=\sum_ia_i>0$。定义$\tau_A=A^{-1}\sum_ia_i\tau_i$与
  $\tau_I=\int_0^\infty tI(t)dt/\int_0^\infty I(t)dt$。直接积分得
  $\int_0^\infty I(t)dt=\sum_ia_i\tau_i$、$\int_0^\infty tI(t)dt=\sum_ia_i\tau_i^2$，故
  $\tau_I=\sum_ia_i\tau_i^2/\sum_ja_j\tau_j$。由加权Cauchy–Schwarz不等式，$\tau_I\ge\tau_A$；
  两者之差是以$a_i/A$为权重的寿命非负方差再除以$\sum_ia_i\tau_i/A$。等号成立当且仅当所有
  $a_i>0$的组分具有相同$\tau_i$。这些公式不包含额外背景或仪器卷积。

  Module layout / 模块布局：
  * `Definitions` — 模型结构 `FLTMOM.MultiexponentialDecay`（字段 `a` / `τ` / `ha` / `hτ` / `hA`）
    与定义 `intensity`、`totalAmplitude`、`firstMoment`、`secondMoment`、`tauA`、`tauI`、
    `weightVariance`、`UniformLifetime`，以及 kernel 量纲 / 单位接口 `lifetimeDimension`、
    `decayRateDimension`、`tauAQuantity`、`tauIQuantity`、`tauAInSeconds`。
  * `Proofs.Moments` — 单组分反常积分 $\int_0^\infty e^{-t/\tau}dt=\tau$、
    $\int_0^\infty te^{-t/\tau}dt=\tau^2$ 及其可积性，以及
    `integral_intensity` / `integral_mul_intensity` / `tauI_eq_closed_form`。
  * `Proofs.Ordering` — `weighted_cauchy_schwarz`、`tauA_le_tauI`、`weightVariance_eq`、
    `tauI_sub_tauA_eq`、`tauI_eq_tauA_iff_of_pos`、`tauA_eq_of_uniform`、
    `tauI_eq_tauA_iff_uniform`。
  * `Proofs.Checks` — `twoComponent` / `singleComponent` 模型族与具体实例
    `twoComponentExample`（$\tau_A=3/2<\tau_I=5/3$）、`singleComponentExample`
    （$\tau_A=\tau_I=3$）以及 `model_nonempty`。
  * `Proofs` — 证明模块汇总。
  * `Statements` — 打包命题 `IntegralMomentStatement` / `ClosedFormStatement` /
    `VarianceDifferenceStatement` / `OrderingStatement` / `EqualityStatement` /
    `LifetimeMomentsStatement`，主定理 `FLTMOM.fltmom_main` 与解包定理
    `FLTMOM.fltmom_unpacked`。

  Scope notes / 范围说明：主定理 `FLTMOM.fltmom_main` 只使用理论卡列出的对象与假设
  （$a_i\ge0$、$\tau_i>0$、$A>0$，以及卡片末句「不含额外背景与仪器卷积」）。模型结构
  `MultiexponentialDecay` 的字段即这些卡片假设，已通过投影导出，并由 `FLTMOM.fltmom_unpacked`
  解包为不含结构的原始陈述。卡片未声明而形式化需要的前提：无（`report.json.premise_gaps` 为空数组）。
  本工件把 $\int_0^\infty$ 解释为 $(0,\infty)$ 上的 Lebesgue（Bochner）积分；端点 $\{0\}$ 的测度为零，
  因此与闭区间 $[0,\infty)$ 上的积分一致。本工件不对含背景项或仪器卷积的衰减作任何断言。

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0) and kernel-1.0.0, as pinned by the task
  payload. The only imports outside the package are the kernel module `ChemLean.Kernel.Units`
  (which re-exports `ChemLean.Kernel.Dimensions`) plus the minimal Mathlib modules
  `Mathlib.Analysis.SpecialFunctions.Gamma.Basic` (the Gamma-function improper integral
  `Real.integral_rpow_mul_exp_neg_mul_Ioi`) and
  `Mathlib.Algebra.Order.BigOperators.Ring.Finset` (the finset Cauchy–Schwarz inequality
  `Finset.sum_mul_sq_le_sq_mul_sq`); the artifact does not import the umbrella `Mathlib` module.
-/
