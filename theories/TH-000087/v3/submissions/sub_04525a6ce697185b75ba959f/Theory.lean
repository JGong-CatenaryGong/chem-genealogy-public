/-
  Theory TH-000087 — Franck–Condon factors and the Huang–Rhys Poisson distribution
  Root module (`entry_file`).

  The theory card describes the vibrational overlap intensities of two harmonic
  potential-energy surfaces with equal mass `m` and angular frequency `ω` whose
  equilibria are displaced by `Δq`.  Out of the initial vibrational ground state
  the Franck–Condon intensity of the final vibrational level `v` is the Poisson
  weight

      P_v = |⟨v'|0⟩|² = e^{-S} S^v / v!,      v = 0, 1, 2, …,

  with the Huang–Rhys factor `S = λ/(ħω) = m ω (Δq)²/(2ħ)`, `λ` the
  reorganization energy.  The card asserts the normalization `∑_v P_v = 1`, the
  mean `∑_v v P_v = S`, the variance `∑_v (v - S)² P_v = S` and the generating
  function `∑_v P_v z^v = e^{S(z-1)}`, and it states that these results require
  equal frequencies, harmonic surfaces, no mode mixing and a purely displaced
  equilibrium.

  Organization of the artifact.

  * `Definitions.lean` introduces the Poisson weight `FCPOIS.fcIntensity`, the two
    displayed definitions of the Huang–Rhys factor
    (`FCPOIS.huangRhysFromGeometry`, `FCPOIS.huangRhysFromReorganization`), the
    reduced Planck constant `FCPOIS.reducedPlanck` built on the shared kernel
    interface `ChemLean.Kernel.PhysicalConstants`, and the bundled displaced
    equal-frequency model `FCPOIS.DisplacedEqualFrequencyModel` together with its
    projections (positivity of `m`, `ω`, `ħ`) and the identity
    `S = λ/(ħω) = m ω (Δq)²/(2ħ)`.
  * `Proofs.lean` proves the analytic core: the exponential series, the
    normalization `∑_v P_v = 1`, the generating function, and the shift
    identities `(v+1) P_{v+1} = S P_v`, `(v+2)(v+1) P_{v+2} = S² P_v` that yield
    the mean, the falling-factorial moment, the second moment and the variance.
  * `Statements.lean` states the card's identities in `tsum` form
    (`FCPOIS.fcIntensity_tsum_sum`, `FCPOIS.fcIntensity_generating`,
    `FCPOIS.fcIntensity_tsum_mean`, `FCPOIS.fcIntensity_tsum_variance`), the
    probability interpretation `0 ≤ P_v ≤ 1`, the Poisson signature
    `FCPOIS.fcIntensity_variance_eq_mean`, the instantiation of every identity on
    the bundled model, and concrete non-triviality witnesses.
  * `Theory.lean` (this file) imports the three modules as the entry point.

  Fidelity to the card.  The formalization proves exactly the four identities and
  their immediate probability consequences for the Poisson form that the card
  *gives* for `P_v`.  It does not re-derive the harmonic-oscillator overlap
  integral `⟨v'|0⟩ = e^{-S/2} S^{v/2}/√(v!)` from the Hermite eigenfunctions, does
  not model mode mixing or Duschinsky rotation, and does not treat surfaces of
  different frequencies; the card itself says that those cases "require a
  different overlap model".  The equality of the card's two displays of `S` is
  proved under the card's own reorganization-energy relation
  `λ = m ω² (Δq)²/2`.  All results hold for arbitrary real `S`; the probability
  interpretation additionally assumes `S ≥ 0`, which the model provides from
  `m > 0`, `ω > 0`, `ħ > 0`.

  理论卡 TH-000087 —— Franck–Condon 因子与 Huang–Rhys Poisson 分布，根模块。

  卡片描述质量 `m`、角频率 `ω` 相同而平衡位置相差 `Δq` 的两个谐振势能面，
  从初始振动基态出发、末振动能级 `v` 的 Franck–Condon 强度为 Poisson 权重
  `P_v = e^{-S} S^v / v!`，其中 Huang–Rhys 因子 `S = λ/(ħω) = m ω (Δq)²/(2ħ)`，
  `λ` 为重组能；卡片断言归一化 `∑_v P_v = 1`、均值 `∑_v v P_v = S`、
  方差 `∑_v (v-S)² P_v = S` 与生成函数 `∑_v P_v z^v = e^{S(z-1)}`，
  并指出这些结论要求等频谐振面、无模式混合且只有平衡位置位移。

  工件组织：`Definitions.lean` 给出 Poisson 权重 `FCPOIS.fcIntensity`、卡片
  两个 `S` 定义、基于共享 kernel 接口 `ChemLean.Kernel.PhysicalConstants` 的
  `ħ = h/(2π)`，以及打包的等频纯位移模型与其投影、
  `S = λ/(ħω) = m ω (Δq)²/(2ħ)` 恒等式；`Proofs.lean` 证明解析核心（指数级数、
  归一化、生成函数、位移恒等式、均值/第二阶乘矩/二阶矩/方差）；
  `Statements.lean` 以 `tsum` 形式陈述卡片四个恒等式、概率解释
  `0 ≤ P_v ≤ 1`、Poisson 特征 `FCPOIS.fcIntensity_variance_eq_mean`、
  打包模型上的实例化与非平凡性见证；本文件作为入口 import 上述三个模块。

  忠实性：本工件只证明卡片明确给出的 Poisson 形式的四个恒等式及其直接概率
  推论；不从 Hermite 本征函数重新推导重叠积分
  `⟨v'|0⟩ = e^{-S/2} S^{v/2}/√(v!)`，不建模模式混合或 Duschinsky 转动，
  也不处理频率不同的势能面（卡片明确指出这些情形“需采用其他重叠模型”）。
  卡片两种 `S` 显示在卡片自身的重组能关系 `λ = m ω² (Δq)²/2` 下证明相等。
-/
import Definitions
import Proofs
import Statements
