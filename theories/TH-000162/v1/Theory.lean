/-
  TH-000162 — Kinetic Theory of Ideal Gases and Monatomic Internal Energy
  Root module.

  The theory card states: for `N` identical point molecules of mass `m` in a
  volume `V`, with isotropic velocities and elastic collisions with the walls,
  the kinetic theory of gases gives the pressure relation `p V = ⅓ N m ⟨v²⟩`.
  Combining this with the ideal-gas equation `p V = N k_B T` gives the mean
  translational kinetic energy `K̄ = ½ m ⟨v²⟩ = (3/2) k_B T` per molecule and
  the monatomic internal energy `U = N K̄ = (3/2) N k_B T = (3/2) n R T`.  The
  root-mean-square speed is `v_rms = √⟨v²⟩ = √(3 k_B T / m)`.  The model assumes
  point particles, random isotropic motion, elastic collisions, negligible
  intermolecular forces and no internal degrees of freedom; molecular rotation
  and vibration modify the monatomic result and are not included in `U` here.

  The artifact is organized as follows.

  * `Definitions.lean` fixes the model: the cartesian mean-square velocity
    components `meanSquareComponent` and the mean square speed
    `meanSquareSpeed`; the isotropy predicate `Isotropic`; the elastic-collision
    axis pressure `axisPressure` and the gas pressure `pressure`; the mean
    translational kinetic energy `meanKineticEnergy`; the monatomic internal
    energy `internalEnergy`; the amount of substance `numberOfMoles`; and the
    root-mean-square speed `rmsSpeed`.  The elementary identities
    `meanSquareSpeed_eq_sum_components`,
    `meanSquareComponent_of_isotropic` and the nonnegativity lemmas are proved
    here.
  * `Proofs.lean` derives the physics: the three axis pressures add up to the
    momentum flux `(N/V) m ⟨v²⟩` (`sum_axisPressure`); isotropy makes them equal
    to the gas pressure (`pressure_eq_axisPressure`), so `3 p = (N/V) m ⟨v²⟩`
    (`three_mul_pressure`) and `p V = ⅓ N m ⟨v²⟩` (`pressure_relation`);
    combining with `p V = N k_B T` gives `K̄ = (3/2) k_B T`
    (`meanKineticEnergy_eq_three_halves`), `⟨v²⟩ = 3 k_B T / m`
    (`meanSquareSpeed_eq_three_kT_div_m`), `U = (3/2) N k_B T`
    (`internalEnergy_eq_three_halves`), `U = (3/2) n R T`
    (`internalEnergy_eq_molar`) and `v_rms = √(3 k_B T / m)` (`rmsSpeed_eq`),
    together with positivity of `U` and `v_rms`.
  * `Statements.lean` states the card-level capstone `idealGas_main` and
    provides the concrete three-molecule witness
    `witnessVelocity`/`witness_main` whose evaluated values
    `p = 2`, `K̄ = 1`, `U = 3`, `v_rms = 1` show that the hypotheses are
    simultaneously satisfiable and the formulas are not vacuous.
  * `Theory.lean` (this file) imports the modules as the entry point.

  Fidelity.  The gas is a finite sample of point molecules indexed by a finite
  type `ι`, so the number of molecules is `N = Fintype.card ι`; the molecular
  velocities are functions `v : ι → Fin 3 → ℝ`, with exactly three translational
  degrees of freedom.  "Isotropic velocities" is formalized as equality of the
  three cartesian mean-square components, which is the property used by the
  kinetic derivation.  The pressure is *derived*, not postulated: `axisPressure`
  is the momentum flux delivered by elastic collisions, and `pressure_relation`
  proves `p V = ⅓ N m ⟨v²⟩`.  The ideal-gas equation `p V = N k_B T` is not
  derived from the microscopic model; it enters as the explicit hypothesis
  `hideal`, exactly as the card's phrase "combining this with `pV = N k_B T`"
  requires.  The constants `k_B`, `N_A`, `R` and the identity `R = N_A k_B` come
  from the shared kernel interface `ChemLean.Kernel.PhysicalConstants`; no
  numerical constants are hardcoded.  The microscopic collision-rate derivation
  of the momentum flux is not formalized (the flux is taken as the definition of
  the axis pressure), and the identification of the kinetic wall pressure with
  the thermodynamic pressure is part of the `hideal` bridge; both are recorded in
  `report.json.premise_gaps`.  No further physical premise is assumed.

  理论卡 TH-000162 —— 理想气体动理论与单原子内能，根模块。

  理论卡陈述：对体积 `V` 内 `N` 个质量为 `m`、速度各向同性且与器壁弹性碰撞的
  相同点分子，气体动理论给出压强关系 `p V = ⅓ N m ⟨v²⟩`。结合理想气体方程
  `p V = N k_B T`，得每个分子的平均平动动能
  `K̄ = ½ m ⟨v²⟩ = (3/2) k_B T` 与单原子内能
  `U = N K̄ = (3/2) N k_B T = (3/2) n R T`。方均根速率为
  `v_rms = √⟨v²⟩ = √(3 k_B T / m)`。模型假设点粒子、随机各向同性运动、弹性碰撞、
  可忽略的分子间力且无内部自由度；分子转动与振动会改变单原子结果，不计入此处
  `U`。

  工件组织如下。

  * `Definitions.lean` 固定模型：笛卡尔速度分量均方值 `meanSquareComponent` 与
    均方速率 `meanSquareSpeed`；各向同性谓词 `Isotropic`；弹性碰撞轴向压强
    `axisPressure` 与气体压强 `pressure`；平均平动动能 `meanKineticEnergy`；
    单原子内能 `internalEnergy`；物质的量 `numberOfMoles`；方均根速率 `rmsSpeed`。
    基本恒等式 `meanSquareSpeed_eq_sum_components`、
    `meanSquareComponent_of_isotropic` 与非负性引理在此证明。
  * `Proofs.lean` 推导物理内容：三个轴向压强之和等于动量流通量
    `(N/V) m ⟨v²⟩`（`sum_axisPressure`）；各向同性使它们都等于气体压强
    （`pressure_eq_axisPressure`），故 `3 p = (N/V) m ⟨v²⟩`
    （`three_mul_pressure`），即 `p V = ⅓ N m ⟨v²⟩`（`pressure_relation`）；
    与 `p V = N k_B T` 结合得 `K̄ = (3/2) k_B T`
    （`meanKineticEnergy_eq_three_halves`）、`⟨v²⟩ = 3 k_B T / m`
    （`meanSquareSpeed_eq_three_kT_div_m`）、`U = (3/2) N k_B T`
    （`internalEnergy_eq_three_halves`）、`U = (3/2) n R T`
    （`internalEnergy_eq_molar`）与 `v_rms = √(3 k_B T / m)`（`rmsSpeed_eq`），
    以及 `U` 与 `v_rms` 的正性。
  * `Statements.lean` 陈述卡片级总定理 `idealGas_main`，并给出具体三分子见证
    `witnessVelocity`/`witness_main`，其求值 `p = 2`、`K̄ = 1`、`U = 3`、
    `v_rms = 1` 说明假设可同时满足、公式非空。
  * `Theory.lean`（本文件）作为入口 import 上述模块。

  忠实性。气体是由有限类型 `ι` 标号的有限样本，故分子数 `N = Fintype.card ι`；
  分子速度是函数 `v : ι → Fin 3 → ℝ`，恰有三个平动自由度。“速度各向同性”形式化
  为三个笛卡尔分量均方值相等，这正是动理论推导所用的性质。压强是*导出的*而非
  假设的：`axisPressure` 是弹性碰撞传递的动量流通量，`pressure_relation` 证明
  `p V = ⅓ N m ⟨v²⟩`。理想气体方程 `p V = N k_B T` 不由微观模型推导；它作为
  显式假设 `hideal` 进入，正对应理论卡“结合 `pV = N k_B T`”的说法。常量 `k_B`、
  `N_A`、`R` 及恒等式 `R = N_A k_B` 取自共享 kernel 接口
  `ChemLean.Kernel.PhysicalConstants`，未硬编码数值常量。动量流通量的微观碰撞率
  推导未形式化（流通量取作轴向压强的定义），动理论器壁压强与热力学压强的认同属于
  `hideal` 桥接；两者都记录在 `report.json.premise_gaps`。除此之外不假设额外物理
  前提。
-/
import Statements
