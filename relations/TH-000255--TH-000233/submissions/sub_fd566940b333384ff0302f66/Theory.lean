import Definitions
import Statements
import Proofs

/-!
# 关系工件：TH-000255 ↔ TH-000233 / Relation artifact

【中文】本工件分析“无定形与无序聚集体的异质约束”（左端 TH-000255，版本 1）与“有序双指数
荧光衰减的结构可识别性”（右端 TH-000233，版本 1）在声明候选空间内的形式化关系。主声明为
`ChemRelation.Result`。

结论摘要：
* 在候选空间（左端限制到 `Fin 2`、权重等于右端归一化振幅、速率取右端有序速率的交叠）内，
  右端可容许双指数参数经 `ChemRelation.normModel` 嵌入左端；左端归一化发射等于右端轨迹
  除以总振幅（`ChemRelation.emission_normModel`）；左端曲率不变量等于
  $\frac{a_f a_s(\lambda_f-\lambda_s)^2}{(a_f+a_s)^2}>0$（`ChemRelation.curvature_normModel_formula`、
  `ChemRelation.curvature_normModel_pos`）。
* 反向地，左端任一有序二环境模型（`ChemRelation.OrderedTwoEnv`）经 `ChemRelation.toTwoExp`
  重编码为右端可容许参数且轨迹逐点相同（`ChemRelation.toTwoExp_admissible`、
  `ChemRelation.trace_toTwoExp`）；由右端主定理 `DECAYID.main_uniqueness` 得到左端有序
  二环境子类的参数可识别性（`ChemRelation.orderedTwoEnv_identifiable`）。
* 因此认证的是**归一化二环境交集上的条件组合**：左端的曲率/异质性判据适用于右端模型，
  右端的参数可识别性转移到左端有序二环境子类。左端一般有限异质模型（任意 $n$、允许零速率
  或相等速率）与右端一般双指数模型不等价；两侧主结果（左端曲率判据 vs. 右端参数唯一性）
  也不是结果等价。
* 桥的必要性与边界由 `ChemRelation.raw_trace_not_left_normalized`（未归一化的右端轨迹不在
  左端归一化类）、`ChemRelation.witness_scale_loss`（归一化丢失总振幅）和
  `ChemRelation.zeroRate_witness_not_overlap`（左端零速率见证不在右端参数域）记录。

[English] This artifact analyzes the relation between "Amorphous and Disordered Aggregate
Heterogeneous Confinement" (left TH-000255, version 1) and "Structural Identifiability of an
Ordered Two-Exponential Fluorescence Decay" (right TH-000233, version 1) inside the declared
candidate space. The main declaration is `ChemRelation.Result`.

Summary:
* Inside the candidate space (left restricted to `Fin 2`, weights equal to normalized right
  amplitudes, rates equal to the right ordered rates), a right admissible two-exponential parameter
  embeds into the left theory via `ChemRelation.normModel`; the left normalized emission equals the
  right trace divided by the total amplitude (`ChemRelation.emission_normModel`); the left curvature
  invariant equals $\frac{a_f a_s(\lambda_f-\lambda_s)^2}{(a_f+a_s)^2}>0$
  (`ChemRelation.curvature_normModel_formula`, `ChemRelation.curvature_normModel_pos`).
* Conversely, any ordered left two-environment model (`ChemRelation.OrderedTwoEnv`) re-encodes via
  `ChemRelation.toTwoExp` into right admissible parameters with pointwise identical traces
  (`ChemRelation.toTwoExp_admissible`, `ChemRelation.trace_toTwoExp`); the right main theorem
  `DECAYID.main_uniqueness` yields parameter identifiability for the left ordered two-environment
  subclass (`ChemRelation.orderedTwoEnv_identifiable`).
* Thus what is certified is a **conditional composition on the normalized two-environment
  intersection**: the left curvature/heterogeneity criterion applies to right models, and the right
  parameter identifiability transfers to the left ordered two-environment subclass. The general left
  finite heterogeneous model (arbitrary $n$, allowing zero or equal rates) is not equivalent to the
  general right two-exponential model; the two main results (left curvature criterion vs. right
  parameter uniqueness) are not result-equivalent either.
* Necessity and boundaries of the bridge are recorded by
  `ChemRelation.raw_trace_not_left_normalized` (an unnormalized right trace is not in the left
  normalized class), `ChemRelation.witness_scale_loss` (normalization loses the total amplitude)
  and `ChemRelation.zeroRate_witness_not_overlap` (the left zero-rate witness is outside the right
  parameter domain).
-/
