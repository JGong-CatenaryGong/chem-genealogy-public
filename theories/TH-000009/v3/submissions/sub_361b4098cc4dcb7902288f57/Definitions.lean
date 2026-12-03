/-
  ChemRelation — definitions for the formal relation between
  TH-000009 Marcus Theory (Marcus 反应理论) and
  TH-000043 Nernst Equation (Nernst 方程).

  Relation task / 关系任务: explore, inside an explicit candidate space fixed by
  the two accepted formal interfaces, whether the Marcus two-parabola activation
  relation and the Nernst equilibrium equation stand in a strict provable
  relation.

  What is compared / 比较对象:
  * left  (TH-000009): `Marcus.barrier`, `Marcus.activationFreeEnergy`,
    `Marcus.activationRelation`, `Marcus.barrier_eq_zero_iff`,
    `Marcus.invertedRegion`, `Marcus.normalRegion`;
  * right (TH-000043): the kernel bridge `ElectrochemicalCell.deltaG`
    (`ΔrG = -nFE`), `Nernst.potential` (`E(Q) = E° - (RT/nF)·ln Q`),
    `Nernst.nernst_equation`, `Nernst.deltaG_neg_div`,
    `Nernst.deltaG_injective`.

  The shared object / 共享对象: the reaction Gibbs energy.  The left endpoint
  treats the reaction free energy `ΔG°` as the driving-force variable of the
  two-parabola model; the right endpoint relates the reaction Gibbs energy
  `ΔrG` to the cell potential through `ΔrG = -nFE` and to the reaction
  quotient through `ΔrG = ΔrG° + RT ln Q`.  The bridge below identifies the
  left driving-force variable with the right electrochemical reaction Gibbs
  energy at potential `E`.

  Bridge and models / 桥与模型:
  * `MarcusNernstBridge cell lam dG E` — explicit `Prop` structure: `0 < λ`,
    `0 < n`, and `dG = cell.deltaG E` (`= -nFE`);
  * `barrierAtPotential lam cell E` — the Marcus barrier as a function of the
    electrode potential, `ΔG‡(-nFE)`;
  * `barrierAtQuotient lam cell Q` — the same barrier composed with the Nernst
    potential, `ΔG‡(cell.deltaG (potential cell Q))`;
  * `barrierlessPotential lam cell = λ/(nF)` — the electrode potential at which
    the Marcus barrier vanishes (derived, not postulated);
  * `barrierlessQuotient lam cell = exp((nF·E° - λ)/(RT))` — the reaction
    quotient at which the composed barrier vanishes (derived);
  * `standardDrivingForce cell = cell.deltaG cell.E_std = -nF·E°` — the
    standard electrochemical driving force.

  These definitions introduce no physical premise beyond fixing the formal
  bridge and the composed quantities; every theorem that uses the bridge takes
  it as an explicit hypothesis.  The bridge and the inherited model assumptions
  are recorded in `report.json` (`premise_gaps`) and `manifest.json`
  (`bridge_premises`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No blanket `import Mathlib`; the two imports below are the source-annotated
  interface copies of the accepted artifacts.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.Kernel

noncomputable section

/-- Marcus–Nernst 桥前提（中文）：左端 Marcus 二抛物线模型的驱动力变量 `dG`
（反应自由能）等于右端可逆电池在电极电位 `E` 处的反应 Gibbs 能
`ΔrG = cell.deltaG E = -nFE`；并要求重组能 `0 < λ` 与转移电子数
`0 < n`。该结构是作为显式假设传入的 `Prop`，不是公理；它把左端的
反应自由能变量与右端的电化学反应 Gibbs 能识别为同一物理量。

Marcus–Nernst bridge premise: the left endpoint's driving-force variable
`dG` (the reaction free energy of the two-parabola model) equals the right
endpoint's reaction Gibbs energy of the reversible cell at electrode
potential `E`, `ΔrG = cell.deltaG E = -nFE`; the reorganization energy
satisfies `0 < λ` and the electron transfer number satisfies `0 < n`.  This
is a `Prop` structure passed as an explicit hypothesis, not an axiom; it
identifies the left reaction-free-energy variable with the right
electrochemical reaction Gibbs energy as one physical quantity. -/
structure MarcusNernstBridge (cell : ElectrochemicalCell) (lam dG E : ℝ) : Prop where
  /-- 重组能为正 / positive reorganization energy. -/
  lam_pos : 0 < lam
  /-- 转移电子数为正 / positive electron transfer number. -/
  n_pos : 0 < cell.n
  /-- 驱动力识别：`dG = ΔrG(E) = -nFE` / driving-force identification. -/
  drivingForce_eq : dG = cell.deltaG E

/-- 以电极电位为自变量的 Marcus 活化自由能（中文）：
`barrierAtPotential lam cell E = ΔG‡(cell.deltaG E) = (λ - nFE)²/(4λ)`。
`E` 是电池电位（V），`lam` 是重组能（J·mol⁻¹），返回值是摩尔活化自由能
（J·mol⁻¹）。

The Marcus activation free energy as a function of the electrode potential:
`barrierAtPotential lam cell E = ΔG‡(cell.deltaG E) = (λ - nFE)²/(4λ)`.
`E` is the cell potential (V), `lam` is the reorganization energy
(J·mol⁻¹), and the value is the molar activation free energy (J·mol⁻¹). -/
noncomputable def barrierAtPotential (lam : ℝ) (cell : ElectrochemicalCell) (E : ℝ) : ℝ :=
  Marcus.barrier lam (cell.deltaG E)

/-- 以反应商为自变量的复合 Marcus 活化自由能（中文）：
`barrierAtQuotient lam cell Q = ΔG‡(cell.deltaG (Nernst.potential cell Q))`，
即先用右端 Nernst 电位 `E(Q)` 求电化学驱动力，再代入左端 Marcus 二次式。
这是两理论条件组合的直接载体。

The composed Marcus activation free energy as a function of the reaction
quotient: `barrierAtQuotient lam cell Q = ΔG‡(cell.deltaG (Nernst.potential
cell Q))`, i.e. first evaluate the right endpoint's Nernst potential `E(Q)`,
then insert the electrochemical driving force into the left endpoint's
Marcus quadratic.  This is the direct carrier of the conditional
composition. -/
noncomputable def barrierAtQuotient (lam : ℝ) (cell : ElectrochemicalCell) (Q : ℝ) : ℝ :=
  Marcus.barrier lam (cell.deltaG (Nernst.potential cell Q))

/-- 无垒电位（中文）：Marcus 活化自由能在地极电位
`E‡ = λ/(nF)` 处为零。该量由 `barrier = 0 ↔ ΔrG = -λ` 与
`ΔrG = -nFE` 联立解出，不是新公设。

Barrierless electrode potential: the Marcus activation free energy vanishes
at the electrode potential `E‡ = λ/(nF)`.  This quantity is solved from
`barrier = 0 ↔ ΔrG = -λ` together with `ΔrG = -nFE`; it is not a new
postulate. -/
noncomputable def barrierlessPotential (lam : ℝ) (cell : ElectrochemicalCell) : ℝ :=
  lam / (cell.n * cell.constants.F)

/-- 无垒反应商（中文）：复合 Marcus 活化自由能
`barrierAtQuotient lam cell Q` 在
`Q‡ = exp((nF·E° - λ)/(RT))` 处为零。该量由 Nernst 电位公式与
无垒电位 `E‡ = λ/(nF)` 联立解出。

Barrierless reaction quotient: the composed Marcus activation free energy
`barrierAtQuotient lam cell Q` vanishes at
`Q‡ = exp((nF·E° - λ)/(RT))`.  This quantity is solved from the Nernst
potential formula and the barrierless potential `E‡ = λ/(nF)`. -/
noncomputable def barrierlessQuotient (lam : ℝ) (cell : ElectrochemicalCell) : ℝ :=
  Real.exp ((cell.n * cell.constants.F * cell.E_std - lam) / (cell.constants.R * cell.T))

/-- 标准电化学驱动力（中文）：`cell.deltaG cell.E_std = -nF·E°`，
即标准反应 Gibbs 能（J·mol⁻¹）。它把右端卡片的标准电位 `E°` 与
左端卡片的标准反应自由能记号联系起来。

Standard electrochemical driving force: `cell.deltaG cell.E_std = -nF·E°`,
the standard reaction Gibbs energy (J·mol⁻¹).  It links the right card's
standard potential `E°` to the left card's standard reaction free-energy
notation. -/
noncomputable def standardDrivingForce (cell : ElectrochemicalCell) : ℝ :=
  cell.deltaG cell.E_std

end

end ChemRelation
