/-
  ChemRelation — statements of the formal relation between
  TH-000009 Marcus Theory (Marcus 反应理论) and
  TH-000043 Nernst Equation (Nernst 方程).

  Relation kind: `conditionalComposition`.
  Result status: `proved`.

  Primary declaration `ChemRelation.Result`.  Let `cell` be a kernel
  `ElectrochemicalCell` (temperature `T > 0`, `R > 0`, `F > 0`, `n ≠ 0`,
  reaction quotient `Q > 0`) and let `lam, dG, ΔGStd, E` be real parameters
  satisfying:

  * the explicit bridge `MarcusNernstBridge cell lam dG E`
    (`0 < λ`, `0 < n`, `dG = cell.deltaG E = -nFE`);
  * the reaction isotherm `dG = ΔGStd + RT·ln Q` (the right card's first
    equation, as an explicit hypothesis);
  * the standard-state bridge `ΔGStd = cell.deltaG cell.E_std = -nF·E°`
    (the right card's implicit standard-state link, as an explicit
    hypothesis, inherited from the right premise gap).

  Then, simultaneously:

  1. the left endpoint's Marcus closed form holds at the electrochemical
     driving force: `ΔG‡ = (λ + dG)²/(4λ)`;
  2. its potential reading holds: `ΔG‡ = (λ - nFE)²/(4λ)`;
  3. the right endpoint's Nernst equation holds:
     `E = E° - (RT/nF)·ln Q`;
  4. the composed form holds:
     `ΔG‡ = (λ + ΔGStd + RT·ln Q)²/(4λ)`;
  5. the barrierless potential is `E‡ = λ/(nF)`:
     `ΔG‡ = 0 ↔ E = E‡`;
  6. the barrierless reaction quotient is
     `Q‡ = exp((nF·E° - λ)/(RT))`:
     `ΔG‡ = 0 ↔ Q = Q‡`.

  The bridge identifies the left endpoint's reaction-free-energy variable
  with the right endpoint's electrochemical reaction Gibbs energy of the same
  electron-transfer reaction.  The theorem does NOT identify the two
  theories physically, does NOT derive one theory from the other, and does
  NOT claim any kinetic, solvent-dynamics, electronic-coupling or
  non-equilibrium-polarization content (see `report.json.premise_gaps`).

  Secondary results / 次要结果:
  * `barrierAtPotential_zero` — at electrochemical equilibrium `E = 0`
    (`ΔrG = 0`), `ΔG‡ = λ/4 > 0`; the Marcus barrierless point is not the
    Nernst equilibrium point;
  * `barrierlessPotential_pos` — `E‡ = λ/(nF) > 0` for `λ > 0`, `n > 0`;
  * `normalRegion_potential` / `invertedRegion_potential` — the Marcus
    normal/inverted regions translated to electrode potentials
    (normal: `E < E‡`; inverted: `E > E‡`);
  * `no_potential_only_barrier_formula` — the Nernst potential data alone
    (independent of `λ`) cannot determine the Marcus barrier; the bridge and
    the reorganization energy are substantive.

  Non-triviality witnesses / 非平凡见证 are in `ChemRelation.Examples`:
  the test cell of the right artifact (`T = R = F = 1`, `n = 2`, `E° = 3`,
  `Q = e`) with `λ = 4`, `E = 5/2`, `dG = -5`, `ΔGStd = -6`, giving
  `ΔG‡ = 1/16`, `E‡ = 2`, and `Q‡ = e²`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

namespace ChemRelation

open ChemLean.Kernel

noncomputable section

/-- 主结果：Marcus 理论与 Nernst 方程在显式驱动力桥下的条件组合（中文）。
设 `cell` 是 kernel 的 `ElectrochemicalCell`，`lam dG ΔGStd E : ℝ`，并设

* 显式桥 `MarcusNernstBridge cell lam dG E`：`0 < λ`、`0 < n`、
  `dG = cell.deltaG E = -nFE`；
* 反应等温式 `h_isotherm : dG = ΔGStd + RT·ln Q`；
* 标准态桥 `h_standard : ΔGStd = cell.deltaG cell.E_std = -nF·E°`。

则同时成立：

1. 左端 Marcus 闭式 `ΔG‡ = (λ + dG)²/(4λ)`；
2. 电位读法 `ΔG‡ = (λ - nFE)²/(4λ)`；
3. 右端 Nernst 方程 `E = E° - (RT/nF)·ln Q`；
4. 复合形式 `ΔG‡ = (λ + ΔGStd + RT·ln Q)²/(4λ)`；
5. 无垒电位 `E‡ = λ/(nF)`：`ΔG‡ = 0 ↔ E = E‡`；
6. 无垒反应商 `Q‡ = exp((nF·E° - λ)/(RT))`：`ΔG‡ = 0 ↔ Q = Q‡`。

桥前提把左端的反应自由能变量识别为同一电子转移反应在右端可逆电池中的
反应 Gibbs 能。本定理不声称两理论物理等价、不声称一理论可由另一理论推出，
也不涉及动力学、溶剂动力学、电子耦合或非平衡极化内容。

Primary result: conditional composition of Marcus theory and the Nernst
equation under the explicit driving-force bridge.  Let `cell` be a kernel
`ElectrochemicalCell`, `lam dG ΔGStd E : ℝ`, and assume

* the explicit bridge `MarcusNernstBridge cell lam dG E`: `0 < λ`, `0 < n`,
  `dG = cell.deltaG E = -nFE`;
* the reaction isotherm `h_isotherm : dG = ΔGStd + RT·ln Q`;
* the standard-state bridge `h_standard : ΔGStd = cell.deltaG cell.E_std
  = -nF·E°`.

Then simultaneously:

1. the left Marcus closed form `ΔG‡ = (λ + dG)²/(4λ)`;
2. the potential reading `ΔG‡ = (λ - nFE)²/(4λ)`;
3. the right Nernst equation `E = E° - (RT/nF)·ln Q`;
4. the composed form `ΔG‡ = (λ + ΔGStd + RT·ln Q)²/(4λ)`;
5. the barrierless potential `E‡ = λ/(nF)`:
   `ΔG‡ = 0 ↔ E = E‡`;
6. the barrierless reaction quotient
   `Q‡ = exp((nF·E° - λ)/(RT))`: `ΔG‡ = 0 ↔ Q = Q‡`.

The bridge identifies the left reaction-free-energy variable with the
reaction Gibbs energy of the same electron-transfer reaction in the right
reversible cell.  The theorem does not claim physical equivalence of the two
theories, does not claim that either theory follows from the other, and has
no kinetic, solvent-dynamical, electronic-coupling or non-equilibrium
polarization content. -/
theorem Result (cell : ElectrochemicalCell) (lam dG ΔGStd E : ℝ)
    (h : MarcusNernstBridge cell lam dG E)
    (h_isotherm : dG = ΔGStd + cell.constants.R * cell.T *
      Real.log cell.quotient.Q)
    (h_standard : ΔGStd = cell.deltaG cell.E_std) :
    Marcus.barrier lam dG = (lam + dG) ^ 2 / (4 * lam)
      ∧ Marcus.barrier lam dG =
          (lam - cell.n * cell.constants.F * E) ^ 2 / (4 * lam)
      ∧ E = cell.E_std - cell.constants.R * cell.T /
          (cell.n * cell.constants.F) * Real.log cell.quotient.Q
      ∧ Marcus.barrier lam dG =
          (lam + ΔGStd + cell.constants.R * cell.T *
            Real.log cell.quotient.Q) ^ 2 / (4 * lam)
      ∧ (Marcus.barrier lam dG = 0 ↔ E = barrierlessPotential lam cell)
      ∧ (Marcus.barrier lam dG = 0 ↔
          cell.quotient.Q = barrierlessQuotient lam cell) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rw [h.drivingForce_eq]
    exact barrierAtPotential_eq cell lam E
  · exact Nernst.nernst_equation cell h.n_pos ΔGStd dG E h_isotherm
      h.drivingForce_eq h_standard
  · rw [h_isotherm]
    unfold Marcus.barrier
    ring
  · rw [h.drivingForce_eq]
    exact barrierAtPotential_eq_zero_iff cell lam E h.lam_pos
  · rw [h.drivingForce_eq]
    have hE : E = Nernst.potential cell cell.quotient.Q := by
      rw [Nernst.potential_def]
      exact Nernst.nernst_equation cell h.n_pos ΔGStd dG E h_isotherm
        h.drivingForce_eq h_standard
    rw [hE]
    change barrierAtQuotient lam cell cell.quotient.Q = 0 ↔
      cell.quotient.Q = barrierlessQuotient lam cell
    exact barrierAtQuotient_eq_zero_iff cell lam cell.quotient.Q h.lam_pos
      cell.quotient.Q_pos

/-! ## Concrete non-triviality witnesses -/

namespace Examples

open ChemLean.Kernel

/-- 桥前提见证（中文）：右端测试电池（`T = R = F = 1`、`n = 2`、
`E° = 3`、`Q = e`）配 `λ = 4`、`E = 5/2`、`dG = -5` 满足
`MarcusNernstBridge`：`0 < 4`、`0 < 2`、`-5 = testCell.deltaG (5/2)`。
这说明桥前提可满足，主结果非空。

Bridge witness: the right artifact's test cell (`T = R = F = 1`, `n = 2`,
`E° = 3`, `Q = e`) with `λ = 4`, `E = 5/2`, `dG = -5` satisfies
`MarcusNernstBridge`: `0 < 4`, `0 < 2`, `-5 = testCell.deltaG (5/2)`.
This shows the bridge premise is satisfiable and the main result is
non-vacuous. -/
theorem demoBridge : MarcusNernstBridge Nernst.Examples.testCell 4 (-5) (5 / 2 : ℝ) where
  lam_pos := by norm_num
  n_pos := Nernst.Examples.testCell_n_pos
  drivingForce_eq := Nernst.Examples.testCell_bridge

/-- 主结果实例（中文）：在 `demoBridge` 的数据上实例化 `ChemRelation.Result`，
同时得到 Marcus 闭式、电位读法、Nernst 方程、复合形式、无垒电位与无垒反应商
六项结论。该定理的非空证明项即 `ChemRelation.Result` 的直接实例。

Instance of the primary result: instantiate `ChemRelation.Result` on the
`demoBridge` data, obtaining all six conclusions (Marcus closed form,
potential reading, Nernst equation, composed form, barrierless potential and
barrierless reaction quotient).  The nonempty proof term is the direct
instantiation of `ChemRelation.Result`. -/
theorem demo_Result :
    Marcus.barrier 4 (-5) = (4 + (-5)) ^ 2 / (4 * 4)
      ∧ Marcus.barrier 4 (-5) =
          (4 - Nernst.Examples.testCell.n * Nernst.Examples.testCell.constants.F *
            (5 / 2 : ℝ)) ^ 2 / (4 * 4)
      ∧ (5 / 2 : ℝ) = Nernst.Examples.testCell.E_std -
          Nernst.Examples.testCell.constants.R * Nernst.Examples.testCell.T /
            (Nernst.Examples.testCell.n * Nernst.Examples.testCell.constants.F) *
              Real.log Nernst.Examples.testCell.quotient.Q
      ∧ Marcus.barrier 4 (-5) =
          (4 + (-6) + Nernst.Examples.testCell.constants.R *
            Nernst.Examples.testCell.T *
              Real.log Nernst.Examples.testCell.quotient.Q) ^ 2 / (4 * 4)
      ∧ (Marcus.barrier 4 (-5) = 0 ↔
          (5 / 2 : ℝ) = barrierlessPotential 4 Nernst.Examples.testCell)
      ∧ (Marcus.barrier 4 (-5) = 0 ↔
          Nernst.Examples.testCell.quotient.Q =
            barrierlessQuotient 4 Nernst.Examples.testCell) :=
  Result Nernst.Examples.testCell 4 (-5) (-6) (5 / 2) demoBridge
    Nernst.Examples.testCell_isotherm Nernst.Examples.testCell_standard

/-- Marcus 闭式的数值（中文）：`ΔG‡(λ=4, ΔG=-5) = (4-5)²/16 = 1/16`。

Numerical Marcus closed form: `ΔG‡(λ=4, ΔG=-5) = (4-5)²/16 = 1/16`. -/
theorem demo_barrier_value : Marcus.barrier 4 (-5) = 1 / 16 := by
  norm_num [Marcus.barrier]

/-- 电位读法的数值（中文）：
`barrierAtPotential 4 testCell (5/2) = (4 - 2·1·(5/2))²/16 = 1/16`。

Numerical potential reading:
`barrierAtPotential 4 testCell (5/2) = (4 - 2·1·(5/2))²/16 = 1/16`. -/
theorem demo_barrierAtPotential_value :
    barrierAtPotential 4 Nernst.Examples.testCell (5 / 2 : ℝ) = 1 / 16 := by
  rw [barrierAtPotential_eq]
  norm_num [Nernst.Examples.testCell, Nernst.Examples.testConstants]

/-- 无垒电位的数值（中文）：`E‡ = λ/(nF) = 4/(2·1) = 2`。

Numerical barrierless potential: `E‡ = λ/(nF) = 4/(2·1) = 2`. -/
theorem demo_barrierlessPotential :
    barrierlessPotential 4 Nernst.Examples.testCell = 2 := by
  unfold barrierlessPotential
  norm_num [Nernst.Examples.testCell, Nernst.Examples.testConstants]

/-- 无垒电位的零垒见证（中文）：在 `E = 2 = E‡` 处
`barrierAtPotential 4 testCell 2 = 0`。

Zero-barrier witness at the barrierless potential: at `E = 2 = E‡`,
`barrierAtPotential 4 testCell 2 = 0`. -/
theorem demo_barrierlessPotential_zero :
    barrierAtPotential 4 Nernst.Examples.testCell 2 = 0 := by
  rw [(barrierAtPotential_eq_zero_iff Nernst.Examples.testCell 4 2 (by norm_num)).mpr
    demo_barrierlessPotential.symm]

/-- 无垒反应商的数值（中文）：`Q‡ = exp((nF·E° - λ)/(RT))
= exp((2·1·3 - 4)/(1·1)) = exp 2`。

Numerical barrierless reaction quotient:
`Q‡ = exp((nF·E° - λ)/(RT)) = exp((2·1·3 - 4)/(1·1)) = exp 2`. -/
theorem demo_barrierlessQuotient :
    barrierlessQuotient 4 Nernst.Examples.testCell = Real.exp 2 := by
  unfold barrierlessQuotient
  norm_num [Nernst.Examples.testCell, Nernst.Examples.testConstants]

/-- 无垒反应商的零垒见证（中文）：在 `Q = e² = Q‡` 处
`barrierAtQuotient 4 testCell (e²) = 0`。

Zero-barrier witness at the barrierless reaction quotient: at `Q = e² = Q‡`,
`barrierAtQuotient 4 testCell (e²) = 0`. -/
theorem demo_barrierlessQuotient_zero :
    barrierAtQuotient 4 Nernst.Examples.testCell (Real.exp 2) = 0 := by
  rw [(barrierAtQuotient_eq_zero_iff Nernst.Examples.testCell 4 (Real.exp 2)
    (by norm_num) (Real.exp_pos 2)).mpr demo_barrierlessQuotient.symm]

/-- 电化学平衡处仍有垒（中文）：在 `E = 0`（即 `ΔrG = 0`）处
`barrierAtPotential 4 testCell 0 = 1`；因此 Marcus 无垒电位 `E‡ = 2` 与
Nernst 电化学平衡电位 `E = 0` 不同，两个判据可区分。

A positive barrier remains at electrochemical equilibrium: at `E = 0`
(i.e. `ΔrG = 0`), `barrierAtPotential 4 testCell 0 = 1`; hence the Marcus
barrierless potential `E‡ = 2` and the Nernst equilibrium potential `E = 0`
are different, and the two criteria are distinguishable. -/
theorem demo_equilibrium_barrier :
    barrierAtPotential 4 Nernst.Examples.testCell 0 = 1 := by
  rw [barrierAtPotential_zero Nernst.Examples.testCell 4 (by norm_num)]
  norm_num

/-- 平衡处垒非零（中文）：`barrierAtPotential 4 testCell 0 ≠ 0`。

The equilibrium barrier is nonzero: `barrierAtPotential 4 testCell 0 ≠ 0`. -/
theorem demo_equilibrium_barrier_ne_zero :
    barrierAtPotential 4 Nernst.Examples.testCell 0 ≠ 0 := by
  rw [demo_equilibrium_barrier]
  norm_num

/-- Nernst 数据不足的排除点（中文）：不存在只依赖电极电位的函数能对所有
`λ > 0` 重现 `testCell` 的 Marcus 垒；`λ` 是 Nernst 接口之外的独立参数。

Exclusion point for insufficient Nernst data: no function of the electrode
potential alone reproduces the `testCell` Marcus barrier for every `λ > 0`;
`λ` is an independent parameter outside the Nernst interface. -/
theorem demo_no_potential_only_barrier_formula :
    ¬ ∃ φ : ℝ → ℝ, ∀ lam : ℝ, 0 < lam →
        φ (0 : ℝ) = barrierAtPotential lam Nernst.Examples.testCell 0 :=
  no_potential_only_barrier_formula Nernst.Examples.testCell

end Examples

end

end ChemRelation
