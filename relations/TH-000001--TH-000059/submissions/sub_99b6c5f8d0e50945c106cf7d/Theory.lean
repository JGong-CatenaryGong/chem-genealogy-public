/-
  ChemRelation — root module for the relation between
  TH-000001 Born–Oppenheimer Approximation (`BO`) and
  TH-000059 Closed-Shell Density-Matrix Formalism (`CSDM`).

  ## Verdict / 结论

  本关系是 **条件组合**（`conditionalComposition`），不是无条件的蕴含、模型内等价或
  结果等价。

  * 左端卡片以固定核模型 `M` 构造势能面：`BO.surface M R n = M.energy R n +
    M.repulsion R`，并定义绝热能隙 `BO.gap`、非绝热度 `BO.eta` 与单曲面域
    `BO.SingleSurface`；已接受的结果是阈值单调性 `BO.domain_mono`、能隙中核排斥消去
    `BO.gap_eq` 以及交叉排除 `BO.crossing_excludes`。
  * 右端卡片由闭壳层行列式定义密度矩阵，给出电子能 `CSDM.electronicEnergy` 与总分子能量
    `CSDM.totalEnergy = E_el + V_nn`；已接受的结果是迹恒等式
    `CSDM.closed_shell_trace_identity`（$\int\rho=\operatorname{Tr}(PS)=2m$）与
    `CSDM.density_matrix_hermitian_statement`（$P=P^\dagger$）。
  * 显式桥 `ChemRelation.bridgePremise` 把某个指定 `BO` 态的固定核电子能与一个按几何索引的
    闭壳层族（`ChemRelation.SCFFamily`）的 `CSDM` 电子能等同起来，并令两侧核排斥能一致，
    二者都经解码映射 `ChemRelation.decode κ`（取实部并乘换算因子）读取。在此桥下，
    `ChemRelation.Result` 证明：势能面组合、能隙组合（核排斥能消去）、`BO.domain_mono`
    的迁移、以电子能相等表述的交叉排除、厄米输入下电子能的实性、单态态空间上 `BO`
    判据的空洞性、每个构型处相同的电子数 $2m$，以及各条款的具体见证。

  ## 化学/物理内容 / Chemical and physical content

  Born–Oppenheimer 近似本身不规定如何求解固定核电子问题；闭壳层 SCF（Hartree–Fock）
  是求解它的标准近似，其总能量正是“电子能 + 核排斥能”。因此可以严格组合的部分是：
  一个闭壳层 SCF 能量面是一个 `BO` 势能面的候选，`BO` 的能隙判据只依赖电子能之差，
  与核排斥能无关；而电子能为实数需要 Fock 矩阵与核哈密顿矩阵厄米，其中密度矩阵的厄米性
  由右端定理无条件给出。该组合不声称两种理论描述同一对象，也不声称 `CSDM` 数据能认证
  `BO` 的有效性。

  ## 桥的必要性 / Necessity of the bridge

  两张卡片没有共同的类型：左端能量是实值 `Quantity Dimension.energy`，右端能量是复数；
  左端有态空间、能隙与导数耦合，右端只有单个闭壳层行列式。没有桥前提时两侧接口不交，
  任何“等同”都无从谈起；`ChemRelation.compatibility_boundary` 给出三个排除点：
  可组合但交叉（电子能相等）的态不属于任何单曲面域；单态态空间上 `BO` 判据对所有正阈值
  成立；非厄米输入下电子能为复数，实部解码有损。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements

-- Axiom audit: every declaration must depend only on `propext`,
-- `Classical.choice` and `Quot.sound`.
#print axioms ChemRelation.Result
#print axioms ChemRelation.compatibility_boundary
#print axioms ChemRelation.Examples
#print axioms ChemRelation.star_finset_sum
#print axioms ChemRelation.decode_total
#print axioms ChemRelation.surface_compose
#print axioms ChemRelation.gap_compose
#print axioms ChemRelation.electronicEnergy_real
#print axioms ChemRelation.decode_lossless
#print axioms ChemRelation.domain_mono_compose
#print axioms ChemRelation.crossing_compose
#print axioms ChemRelation.single_state_vacuous
#print axioms ChemRelation.electron_number_eq
#print axioms ChemRelation.electron_number_invariant
#print axioms ChemRelation.witnessA_bridge
#print axioms ChemRelation.witnessA_domain
#print axioms ChemRelation.witnessB_excluded
#print axioms ChemRelation.witness_density_number
#print axioms ChemRelation.bad_im
#print axioms BO.domain_mono
#print axioms BO.gap_eq
#print axioms BO.crossing_excludes
#print axioms BO.threshold_witness
#print axioms CSDM.closed_shell_trace_identity
#print axioms CSDM.density_matrix_hermitian_statement
