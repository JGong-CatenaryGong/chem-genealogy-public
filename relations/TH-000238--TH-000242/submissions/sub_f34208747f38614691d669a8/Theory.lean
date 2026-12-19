/-
  Entry module for the relation between TH-000238 (Preformed Dimer Mass-Action
  Population Model) and TH-000242 (Excited-State Intramolecular Proton
  Transfer Population and Isotope-Dependent Yield).

  The main declaration `ChemRelation.Result` proves a **mathematical
  coincidence** (`mathematicalCoincidence`) between the two accepted
  formalizations, conditional on the explicit effective-ratio bridge:

  * left canonical form: for `K > 0`, `C > 0`, with
    `r = (√(1 + 8KC) - 1)/2`, the accepted fractions satisfy
    `2d/C = r/(1+r)` and `m/C = 1/(1+r)`
    (`leftCanonicalBridge_proof`);
  * right canonical form: for every `ESIPT.Params` record `p`, with
    `q = k_PT/k_N`, the accepted branch yield satisfies `Y_T = q/(1+q)` and
    `1 - Y_T = 1/(1+q)` (`rightCanonicalBridge_proof`);
  * ratio match: every left `(K, C)` has the concrete right record
    `k_N = 1`, `k_PT = r`, `k_T = 1`, under which `2d/C = Y_T` and
    `m/C = 1 - Y_T` (`ratioMatch_matched`, `fractionIdentification_matched`);
  * monotonicity coincidence: `DIMEREQ.dimerFraction_lt_of_lt` (increasing
    `C` at fixed `K`) and `ESIPT.isotope_branchYield` (increasing `k_PT` at
    fixed `k_N`, `k_T`) are both instances of strict monotonicity of
    `r ↦ r/(1+r)` under this match.

  The bridge is numerical/algebraic only: the ground-state preformed-dimer
  population is not identified with the excited-state ESIPT populations, the
  association constant `K` is not identified with a rate constant, no unit
  conversion is performed, and no kinetic or thermodynamic derivation of `K`
  or `k_PT` is claimed.  No model equivalence, result equivalence, implication,
  conditional composition, observational equivalence, regime limit, premise
  dependency, distinguishability or refutation is proved; the candidate
  physical bridges BP5 (physical process identification) are excluded and
  BP6, BP7 remain open, as recorded in `report.json`.

  本文件是 TH-000238（预形成二聚体质量作用布居模型）与 TH-000242（激发态
  分子内质子转移布居与同位素依赖产率）关系的入口模块。主声明
  `ChemRelation.Result` 证明双方已接受形式化之间的**数学巧合**
  （`mathematicalCoincidence`）：在显式有效比桥下，左侧分数（`K > 0`、
  `C > 0`，`r = (√(1+8KC)-1)/2`）为 `2d/C = r/(1+r)`、`m/C = 1/(1+r)`；
  右侧分支产率（`q = k_PT/k_N`）为 `Y_T = q/(1+q)`、`1 - Y_T = 1/(1+q)`；
  对每个左侧 `(K, C)`，取具体右侧记录 `k_N = 1`、`k_PT = r`、`k_T = 1` 时
  `2d/C = Y_T` 且 `m/C = 1 - Y_T`；并且左侧浓度单调性定理
  `DIMEREQ.dimerFraction_lt_of_lt` 与右侧同位素定理
  `ESIPT.isotope_branchYield` 都是 `r ↦ r/(1+r)` 严格单调性的实例。

  该桥只是数值/代数识别：不把基态预形成二聚体布居识别为激发态 ESIPT 布居，
  不把缔合常数 `K` 识别为速率常数，不做单位换算，也不声称从动力学或热力学
  推导 `K` 或 `k_PT`。不证明模型等价、结果等价、蕴含、条件组合、观测等价、
  极限退化、前提依赖、可区分性或反驳；候选物理桥 BP5（物理过程识别）被排除，
  BP6、BP7 保持 open，详见 `report.json`。
-/
import Proofs
import Statements
