import Statements

/-!
# 关系工件：TH-000240 ↔ TH-000231 / Relation artifact

【中文】本工件分析“二位点 Frenkel 激子的亮态与暗态选择”（左端 TH-000240，版本 1）与“测量
校正的聚集诱导发光操作定义”（右端 TH-000231，版本 1）在声明候选空间内的形式化关系。主声明为
`ChemRelation.Result`。

结论摘要：
* 左端在固定几何、纯二位点 Frenkel 模型内证明：平行偶极下亮 `+` 态的辐射速率等于单体速率的
  两倍、`-` 态速率为零；反平行偶极下两者反转（`FRENKEL2.parallel_radiative_rates`、
  `FRENKEL2.antiparallel_radiative_rates`）。
* 右端测量模型给出：在校准条件 `g_agg B_agg = g_ref B_ref` 下，观测信号增强当且仅当校正量子产额
  增强（`AIEOBS.calibrated_iff_intrinsic`），且信号比等于产额比
  （`AIEOBS.calibrated_ratio_identity`）；未校准时观测增强不由本征产额增强决定
  （`AIEOBS.uncalibrated_inflation`）。
* 桥 BR1（`ChemRelation.YieldAlignment`）把左端单体速率与亮通道速率通过正标尺 $c$ 归一化为
  右端 $(0,1)$ 产额，并把单体对应 `ref`、亮态对应 `agg`。在该显式桥与右端校准前提下，
  `ChemRelation.Result` 证明：右端本征 AIE、校准、观测增强、信号比恒等式同时成立。
  因此认证的关系是**条件组合**（左端选择定则 + 桥 + 右端校准测量定律 ⇒ 观测增强），
  不是两套完整理论的等价，也不是左右主结果的同一。
* 边界与可区分性：同一组左端导出的产额配合校准增益给出观测增强，配合降低的聚集增益则没有
  观测增强（`ChemRelation.observed_not_determined_by_intrinsic`），因此校准前提不可省略；
  左端严格为零的暗通道在归一化桥下产额为 0，与右端 `AIEOBS.MeasurementModel.Phi_pos` 冲突，
  故不在右端测量模型状态空间内（`ChemRelation.dark_state_outside_model`）。
* 具体非空见证：`ChemRelation.witness_Result` 在 $\kappa=3$、$c=1$、单位偶极与平行取向下给出
  $\Phi_{\mathrm{ref}}=3/4$、$\Phi_{\mathrm{agg}}=6/7$ 以及观测增强。

[English] This artifact analyzes the relation between "Two-Site Frenkel Exciton Bright and Dark
State Selection" (left TH-000240, version 1) and "Measurement-Corrected Operational Definition of
Aggregation-Induced Emission" (right TH-000231, version 1) inside the declared candidate space. The
main declaration is `ChemRelation.Result`.

Summary of the conclusion:
* On the left, within the fixed-geometry pure two-site Frenkel model, parallel dipoles give a bright
  `+` state with radiative rate twice the monomer rate and a `-` state with zero rate; antiparallel
  dipoles reverse the two (`FRENKEL2.parallel_radiative_rates`,
  `FRENKEL2.antiparallel_radiative_rates`).
* On the right, the measurement model gives: under calibration `g_agg B_agg = g_ref B_ref`, observed
  signal enhancement is equivalent to corrected quantum-yield enhancement
  (`AIEOBS.calibrated_iff_intrinsic`), and the signal ratio equals the yield ratio
  (`AIEOBS.calibrated_ratio_identity`); without calibration, observed enhancement is not determined
  by intrinsic yield enhancement (`AIEOBS.uncalibrated_inflation`).
* Bridge BR1 (`ChemRelation.YieldAlignment`) normalizes the left monomer rate and bright-channel rate
  into right $(0,1)$ yields through a positive scale $c$, identifying the monomer with `ref` and the
  bright state with `agg`. Under this explicit bridge and the right calibration premise,
  `ChemRelation.Result` proves simultaneously right intrinsic AIE, calibration, observed enhancement
  and the signal-ratio identity. Hence the certified relation is a **conditional composition** (left
  selection rule + bridge + right calibrated measurement law ⇒ observed enhancement), not equivalence
  of the two full theories and not identity of the two main results.
* Boundary and distinguishability: the same left-derived yields with calibrated gain give observed
  enhancement, whereas with a reduced aggregate gain they do not
  (`ChemRelation.observed_not_determined_by_intrinsic`); hence the calibration premise is indispensable.
  The left exactly zero dark channel has yield 0 under the normalization bridge, conflicting with right
  `AIEOBS.MeasurementModel.Phi_pos`, so it lies outside the right measurement-model state space
  (`ChemRelation.dark_state_outside_model`).
* Concrete nonempty witness: `ChemRelation.witness_Result` at $\kappa=3$, $c=1$, the unit dipole and
  parallel orientation gives $\Phi_{\mathrm{ref}}=3/4$, $\Phi_{\mathrm{agg}}=6/7$ and observed
  enhancement.
-/
