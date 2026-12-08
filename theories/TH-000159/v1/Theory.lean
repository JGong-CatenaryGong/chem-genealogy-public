/-
  TH-000159 — Pauli Exclusion Principle
  Root module.

  The theory card states: no two electrons in an atom or molecule may have the
  same set of four quantum numbers `(n, l, m_l, m_s)`.  Equivalently each
  spatial orbital accommodates at most two electrons, which must have opposite
  spins; a subshell of angular-momentum quantum number `l` holds at most
  `2(2l+1)` electrons and a shell of principal quantum number `n` holds at most
  `2n²`.  A Slater determinant containing two identical spin-orbitals vanishes
  identically, so the capacity bounds are a consequence of fermionic
  antisymmetry.  The bounds concern ideal independent-orbital occupations and
  do not assert that electron correlation is absent in real atoms.

  The artifact is organized as follows.

  * `Definitions.lean` fixes the model: the two-valued spin `Spin` and its
    opposite `Spin.opposite`; complete single-particle states
    `SpinOrbital α = α × Spin`; the spatial orbitals `SubshellSpatial l` and
    `ShellSpatial n = Σ l : Fin n, Fin (2*l+1)` together with their
    spin-orbital types; the four quantum numbers `FourQuantumNumbers` with the
    extraction map `shellQuantumNumbers` and its injectivity; the fermionic
    amplitudes `IsFermionic Ψ`; the occupation data `electronsIn` and
    `occupancy`; and the Slater determinant `slaterDet`.
  * `Proofs.lean` derives the physics: a fermionic amplitude vanishes when two
    electrons occupy the same spin-orbital (`fermionic_eq_zero_of_repeated`),
    so a nonzero amplitude forces an injective assignment of spin-orbitals
    (`injective_of_ne_zero`).  It counts spin-orbitals
    (`card_subshellSpinOrbital`, `card_shellSpatial`, `card_shellSpinOrbital`,
    `sum_subshell_capacities`), deduces the capacity bounds
    (`capacity_of_injective`, `subshell_capacity`, `shell_capacity`), proves
    the two-electron capacity of a spatial orbital with opposite spins
    (`electronsIn_card_le_two`, `spin_eq_opposite_of_spatial_eq`), and shows
    that the Slater determinant is a fermionic amplitude
    (`slaterDet_isFermionic`) whose repeated spin-orbitals force it to vanish
    (`slaterDet_eq_zero_of_row_eq`, `slaterDet_eq_zero_of_column_eq`).
  * `Statements.lean` states the card-level results: the general occupation
    statement `pauli_occupation`, the shell capstone `pauli_main`, the subshell
    capstone `pauli_subshell`, the card-wording exclusion
    `pauli_no_repeated_quantum_numbers` and the determinant form
    `pauli_determinant`.  It also records sharpness of the capacities
    (`subshell_capacity_attained`, `shell_capacity_attained`,
    `shell_capacity_eq_sum_subshells`), the concrete capacities `2`, `6`, `10`,
    `2`, `8`, `18` (`capacity_K` … `capacity_shell_3`), and the concrete
    two-electron K-shell Slater determinant `witnessPsi`/`witnessConfig` whose
    value is `1` on `(up, down)`, `-1` after exchange and `0` on the Pauli
    forbidden configuration (`witness_det`, `witness_det_swap`,
    `witness_det_repeated`, `witness_main`).
  * `Theory.lean` (this file) imports the modules as the entry point.

  Fidelity.  "The same set of four quantum numbers" is formalized as "the same
  spin-orbital of the shell": `shellQuantumNumbers` is injective, so two
  electrons share the four quantum numbers exactly when they share the
  spin-orbital.  Fermionic antisymmetry is taken as the explicit hypothesis
  `IsFermionic Ψ` — the card states it as the physical input, and the Slater
  determinant is proved to satisfy it, so the hypothesis is realized and not
  vacuous.  The capacity bounds are consequences of antisymmetry plus counting,
  not extra assumptions: `pauli_occupation` derives injectivity, the
  per-orbital bound, the opposite-spin rule and the total bound from one
  nonzero-amplitude hypothesis.  The spatial quantum numbers are the idealized
  independent-orbital labels `l < n`, `-l ≤ m_l ≤ l`; electron-electron
  interaction, correlation and configuration mixing are outside the model, in
  agreement with the card's own scope caveat.  The amplitude is taken
  real-valued for the interface, while the vanishing theorem is proved for an
  arbitrary field of characteristic zero; both choices are recorded in
  `report.json`.

  理论卡 TH-000159 —— Pauli 不相容原理，根模块。

  理论卡陈述：原子或分子中任意两个电子不能具有完全相同的四个量子数
  `(n, l, m_l, m_s)`。等价地，每个空间轨道至多容纳两个自旋相反的电子；
  角动量量子数为 `l` 的亚层至多容纳 `2(2l+1)` 个电子，主量子数为 `n` 的壳层
  至多容纳 `2n²` 个电子。若 Slater 行列式含两个相同自旋轨道，则行列式恒为零，
  故容量结论源于费米子反对称性。这些界限适用于理想独立轨道占据，并不表示真实
  原子中不存在电子相关。

  工件组织如下。

  * `Definitions.lean` 固定模型：二值自旋 `Spin` 及其相反自旋
    `Spin.opposite`；完全单粒子态 `SpinOrbital α = α × Spin`；空间轨道
    `SubshellSpatial l` 与 `ShellSpatial n = Σ l : Fin n, Fin (2*l+1)` 及其
    自旋轨道类型；四个量子数 `FourQuantumNumbers` 与提取映射
    `shellQuantumNumbers`、`allQuantumNumbers`（覆盖全部壳层）及其单射性；
    费米子振幅 `IsFermionic Ψ`；占据数据
    `electronsIn`、`occupancy`；以及 Slater 行列式 `slaterDet`。
  * `Proofs.lean` 推导物理内容：两个电子占据同一自旋轨道时费米子振幅为零
    （`fermionic_eq_zero_of_repeated`），故振幅非零迫使自旋轨道指派为单射
    （`injective_of_ne_zero`）。它计数自旋轨道（`card_subshellSpinOrbital`、
    `card_shellSpatial`、`card_shellSpinOrbital`、`sum_subshell_capacities`），
    推出容量界限（`capacity_of_injective`、`subshell_capacity`、
    `shell_capacity`），证明空间轨道的两电子容量与自旋相反规则
    （`electronsIn_card_le_two`、`spin_eq_opposite_of_spatial_eq`），并证明
    Slater 行列式是费米子振幅（`slaterDet_isFermionic`），重复自旋轨道使其
    为零（`slaterDet_eq_zero_of_row_eq`、`slaterDet_eq_zero_of_column_eq`）。
  * `Statements.lean` 陈述卡片级结论：一般占据定理 `pauli_occupation`、壳层
    总定理 `pauli_main`、亚层总定理 `pauli_subshell`、卡片措辞的排除定理
    `pauli_no_repeated_quantum_numbers` 与行列式形式 `pauli_determinant`。
    它还记录容量的紧性（`subshell_capacity_attained`、`shell_capacity_attained`、
    `shell_capacity_eq_sum_subshells`）、具体容量 `2`、`6`、`10`、`2`、`8`、`18`
    （`capacity_K` 等），以及具体两电子 K 壳层 Slater 行列式
    `witnessPsi`/`witnessConfig`：在 `(up, down)` 上取值 `1`，交换后为 `-1`，
    在 Pauli 禁戒组态上为 `0`（`witness_det`、`witness_det_swap`、
    `witness_det_repeated`、`witness_main`）。
  * `Theory.lean`（本文件）作为入口 import 上述模块。

  忠实性。“具有完全相同的四个量子数”形式化为“占据壳层的同一个自旋轨道”：
  `shellQuantumNumbers` 是单射，故两个电子具有相同四量子数当且仅当它们占据同一
  自旋轨道。费米子反对称性作为显式假设 `IsFermionic Ψ` 进入——卡片把它作为物理
  输入陈述，而 Slater 行列式被证明满足它，因此该假设可实现、非空。容量界限由
  反对称性加计数推出，而非额外假设：`pauli_occupation` 由单一的“振幅非零”
  假设同时推出单射性、每轨道上界、自旋相反规则与总数上界。空间量子数是理想
  独立轨道标号 `l < n`、`-l ≤ m_l ≤ l`；电子—电子相互作用、电子相关与组态混合
  不在模型之内，与卡片自身的适用范围限定一致。为接口方便振幅取实值，而消失定理
  对任意特征零域证明；两种选择都记录在 `report.json` 中。
-/
import Statements
