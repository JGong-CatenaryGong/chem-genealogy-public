/-
  Entry module for the relation between TH-000255 (AIEHET: Amorphous and
  Disordered Aggregate Heterogeneous Confinement) and TH-000097 (FLTMOM:
  Multiexponential Decay Lifetime Moments and Ordering).

  The relation is a conditional composition (`conditionalComposition`) on the
  shared finite weighted exponential mixture, under the definitional decoder
  `ChemRelation.bridgeModel` that maps a right-hand multiexponential model
  `M : FLTMOM.MultiexponentialDecay n` to a left-hand finite heterogeneous
  local-decay model on the positive-amplitude support

    `PosSupport M = {i : Fin n // 0 < M.a i}`,
    `w_i = a_i / A` (`A = M.totalAmplitude`),
    `λ_i = 1 / τ_i`.

  Summary of proved content (`ChemRelation.Result`, for every `M`):

  * `ChemRelation.intensity_eq_amplitude_mul_emission`:
    `M.intensity t = A * AIEHET.emission (bridgeModel M) t` for every `t`, so
    the normalized left emission is the right intensity divided by `A`;
  * `ChemRelation.meanRate_bridgeModel` and
    `ChemRelation.secondMoment_bridgeModel`: the left initial log-slope
    mean rate and initial curvature decode to the `a_i / A`-weighted moments
    of the reciprocal lifetimes `1 / τ_i`;
  * `ChemRelation.integral_emission_eq_tauA` and
    `ChemRelation.integral_mul_emission_eq_secondMoment_div`: the two right
    integral moments are precisely the two integral moments of the left
    normalized emission trace, and `ChemRelation.tauI_eq_emission_ratio`
    identifies `τ_I` as their ratio;
  * `ChemRelation.curvature_pos_iff_tau_strict`:
    `0 < AIEHET.curvatureInvariant (bridgeModel M) ↔ M.tauA < M.tauI`;
  * `ChemRelation.curvature_eq_zero_iff_tau_eq`:
    `AIEHET.curvatureInvariant (bridgeModel M) = 0 ↔ M.tauI = M.tauA`;
  * `ChemRelation.curvature_pos_iff_distinct_lifetimes` and
    `ChemRelation.curvature_pos_iff_not_uniform`: the strict curvature
    criterion translates to the existence of two positive-amplitude
    components with distinct lifetimes, equivalently to the negation of the
    right `UniformLifetime` condition.

  Non-empty concrete witness: `ChemRelation.Witness.witness_Result`
  (`M = FLTMOM.twoComponentExample`, `a = (1,1)`, `τ = (1,2)`), with numerical
  checks `witness_meanRate` (`3/4`), `witness_secondMoment` (`5/8`),
  `witness_curvature` (`1/16 > 0`), `witness_tau_strict` (`3/2 < 5/3`) and
  `witness_strict_iff`.

  Compatibility boundaries: `ChemRelation.Witness.boundary_zero_amplitude_component`
  shows a zero-amplitude component with a distinct lifetime is ignored by both
  the support-normalized left decoder and the right `UniformLifetime` criterion;
  `ChemRelation.Witness.boundary_left_zero_rate` shows left models with a zero
  rate (e.g. `AIEHET.witnessHeterogeneous`) lie outside the image of the
  decoder because right lifetimes are strictly positive.

  入口模块：TH-000255（AIEHET：无定形与无序聚集体的异质约束）与
  TH-000097（FLTMOM：多指数衰减的寿命矩与次序关系）的关系为共享有限加权
  指数混合模型上的条件组合（`conditionalComposition`），定义性解码为
  `ChemRelation.bridgeModel`：在正振幅支撑集上取权重 `w_i = a_i / A`、
  速率 `λ_i = 1 / τ_i`。`ChemRelation.Result` 证明：右侧强度等于 `A` 乘以
  左侧归一化发射；左侧平均速率与二阶矩解码为倒数寿命 `1/τ_i` 的加权一二阶矩；
  右侧积分矩正是左侧归一化发射的两个积分矩，`τ_I` 为其比值；左侧严格曲率
  判据等价于 `τ_A < τ_I`，曲率不变量为零等价于 `τ_I = τ_A`，也等价于存在
  两个正振幅组分寿命不同 / 否定 `UniformLifetime`。非空见证为
  `ChemRelation.Witness.witness_Result`；零振幅组分与左侧零速率边界由
  `boundary_zero_amplitude_component`、`boundary_left_zero_rate` 给出。
-/
import Definitions
import Statements
import Proofs
