import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# 关系定义：共享产额模型的桥与符号映射 / Relation definitions: bridge and symbol mapping

【中文】本模块只定义关系分析使用的桥谓词与符号映射，不重新定义任一端理论的对象。
* `ChemRelation.twoChannelNetwork` 把左端的一对速率 `(k_r, k_nr)`（`k_r>0`、`k_nr ≥ 0`）实现为右端
  两通道并联一阶网络，通道 `0` 为辐射通道、通道 `1` 为非辐射通道；
* `ChemRelation.nonradiativeTotal` 把右端网络中除指定通道 `r` 外的所有通道速率汇总为
  左端的“总非辐射速率”候选 `totalRate N - rate r`；
* `ChemRelation.RateAlignment` 是桥前提 BR3 的形式化：左端给定速率对与右端给定网络及指定通道
  在数值上对齐，即 `k_r = N.rate r` 且 `k_nr = totalRate N - N.rate r`。

[English] This module only defines the bridge predicate and symbol mapping used by the relation analysis;
it does not redefine any object of either endpoint theory.
* `ChemRelation.twoChannelNetwork` realizes a left rate pair `(k_r, k_nr)` (with `k_r>0`, `k_nr ≥ 0`)
  as a right two-channel parallel first-order network, channel `0` being radiative and channel `1`
  nonradiative;
* `ChemRelation.nonradiativeTotal` collects all channels of a right network other than a designated
  channel `r` into the candidate total nonradiative rate `totalRate N - rate r` of the left theory;
* `ChemRelation.RateAlignment` formalizes bridge premise BR3: a given left rate pair and a given right
  network with a designated channel agree numerically, i.e. `k_r = N.rate r` and
  `k_nr = totalRate N - N.rate r`.
-/

namespace ChemRelation

/-- 由左端速率对构造的右端两通道网络：通道 `0` 速率 `kr`、通道 `1` 速率 `knr`。
    
    The right two-channel network built from a left rate pair: channel `0` has rate `kr` and
    channel `1` has rate `knr`. -/
noncomputable def twoChannelNetwork (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    QuantumYield.ParallelDecayNetwork (Fin 2) where
  rate := fun i => if i = 0 then kr else knr
  rate_nonneg := by
    intro i
    by_cases h : i = 0
    · simpa [h] using le_of_lt hkr
    · simpa [h] using hknr
  total_pos := by
    have hsum : (∑ i : Fin 2, (if i = 0 then kr else knr)) = kr + knr := by
      rw [Fin.sum_univ_two]
      norm_num
    rw [hsum]
    exact add_pos_of_pos_of_nonneg hkr hknr

/-- 右端网络中除指定通道 `r` 外的总速率，作为左端“总非辐射速率”的候选：
$k_{nr} = \sum_i k_i - k_r$。
    
    The total rate of a right network outside a designated channel `r`, as the candidate total
    nonradiative rate of the left theory: $k_{nr} = \sum_i k_i - k_r$. -/
noncomputable def nonradiativeTotal {ι : Type*} [Fintype ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (r : ι) : ℝ :=
  QuantumYield.totalRate N - N.rate r

/-- 把参考环境与聚集环境的两个速率打包成左端单形态速率族，用于把左端
    `AIEMORPH.responseAt`/`AIEMORPH.response_sign_criterion` 直接实例化到一对环境上。
    
    Pack the reference- and aggregate-environment rates into a single-morphology left rate family,
    so that the left `AIEMORPH.responseAt`/`AIEMORPH.response_sign_criterion` can be instantiated
    directly on one environment pair. -/
def pairRates (refRate aggRate : ℝ) : Fin 1 → AIEMORPH.Env → ℝ
  | _, AIEMORPH.Env.ref => refRate
  | _, AIEMORPH.Env.agg => aggRate

/-- 桥前提 BR3：左端给定速率对 `(kr, knr)` 与右端网络 `N` 的指定通道 `r` 对齐。
    
    Bridge premise BR3: the given left rate pair `(kr, knr)` is aligned with the designated
    channel `r` of the right network `N`. -/
def RateAlignment {ι : Type*} [Fintype ι] (kr knr : ℝ)
    (N : QuantumYield.ParallelDecayNetwork ι) (r : ι) : Prop :=
  kr = N.rate r ∧ knr = nonradiativeTotal N r

end ChemRelation
