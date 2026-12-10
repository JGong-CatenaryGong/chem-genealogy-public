/-
TH-000089 (WESEL) — Wigner–Eckart 定理与电偶极选择定则：入口模块 / entry module.

分层 / Layers:
* `Definitions` — 角动量本征态 `AngularState`、电偶极球分量 `DipoleComponent`、
  Wigner–Eckart 模型 `SphericalTensorModel`（因子化 + CG 支撑）、三角形/磁量子数谓词、
  阶梯代数 `LadderAlgebra`、反演奇算符 `InversionOdd`。
  Angular-momentum eigenstates, the dipole spherical components, the Wigner–Eckart model
  (factorization + CG support), the triangle/magnetic predicates, the ladder algebra and
  the inversion-odd operator.
* `Statements` — 卡片每一款对应一个定理：因子化推论、三角形与磁量子数定则、
  $\Delta M$ 的对易关系推导、电偶极 $k=1$ 的 $\Delta J$/$\Delta M$ 与 $J=0\to J'=0$ 禁戒、
  宇称选择定则与平凡反演的锐性检查。
  One theorem per card clause: consequences of the factorization, triangle and magnetic
  rules, the commutator derivation of $\Delta M$, the $k=1$ rules including the
  $0\to0$ prohibition, and the parity selection rule with its sharpness check.
* `Proofs` — 汇总主定理（角动量部分与宇称部分各一）、内核 `SelectionRuleInterface`
  实例，以及非平凡性检查。
  The assembled main theorems (one for the angular-momentum part, one for parity), the
  `SelectionRuleInterface` instance, and the nontriviality checks.

模型边界 / Scope: 工件以整数量子数 `J M : ℤ` 建模角动量多重态，矩阵元取实数值，
Wigner–Eckart 因子化与 CG 支撑条件作为显式模型前提；半整数多重态、复矩阵元的相位、
以及从 SU(2) 表示论推出因子化与 CG 支撑的步骤不在陈述范围内（见 `report.json` 的
`premise_gaps`）。The artifact models angular-momentum multiplets by integer quantum
numbers, records matrix elements as reals, and takes the Wigner–Eckart factorization and
the CG support conditions as explicit model premises; half-integer multiplets, complex
phases, and the derivation of the factorization and CG support from SU(2)
representation theory are outside the scope (see `premise_gaps` in `report.json`).
-/
import Definitions
import Statements
import Proofs
