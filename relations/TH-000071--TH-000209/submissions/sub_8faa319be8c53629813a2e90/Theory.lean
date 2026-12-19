/-
  Entry module for the relation between TH-000071 (EDEN: Electron Density and
  the Electrostatic (Feynman) Theorem) and TH-000209 (FOCK: Fermionic Second
  Quantization and Fock Algebra).

  The main declaration `ChemRelation.Result` proves a **conditional
  composition** (`conditionalComposition`) in the candidate space consisting
  of:

  * `K : ℕ` ordered fermionic modes and an occupation pattern
    `n : FOCK.Occ K` with `occCount n = m + 1`;
  * a sigma-finite one-particle measure `μ` on a measurable space `X`;
  * an explicit orbital-realization bridge `B : OrbitalBridge K X μ`, i.e. a
    measurable orthonormal orbital family representing the right-hand modes;
  * the bridge map sending the occupation state `|n⟩` to the normalized
    left-hand Slater determinant `ChemRelation.slaterWave` of the occupied
    orbitals.

  Proved (`ChemRelation.Result`):

  1. `EDEN.electronDensity` of the Slater determinant is the sum of the
     squared moduli of the occupied orbitals;
  2. its integral is the right-hand occupation count `occCount n`;
  3. the right-hand `FOCK.totalNum` eigenvalue on `|n⟩` is the same count;
  4. the accepted left-hand density mass theorem gives `m + 1 = occCount n`;
  5. the normalized Slater determinant has unit `L²` norm;
  6. each right-hand `FOCK.numOp i` has its expected `0/1` eigenvalue.

  The witness `ChemRelation.Witness.witness_Result` instantiates the bridge on
  `K = 2`, `X = Bool` with counting measure, the fully occupied pattern, and
  the two indicator orbitals.  It also records the right-hand creation-order
  exchange signs and exclusion.

  Not claimed: equivalence of the two full theories, equivariance of the
  Jordan–Wigner sign with the determinant phase, general Fock superpositions,
  spin-resolved continuum wavefunctions or a physical Hamiltonian model.

  本文件是 TH-000071（EDEN）与 TH-000209（FOCK）关系的入口模块。主声明
  `ChemRelation.Result` 在候选空间内证明**条件组合**：有限有序模式与占据模式
  `n`（`occCount n = m + 1`）、σ-有限单粒子测度 `μ`、显式轨道实现桥
  `B : OrbitalBridge K X μ`，以及把 `|n⟩` 送到占据轨道归一化 Slater 行列式
  的桥。证明左侧电子密度等于被占轨道模平方之和、其全积分等于右侧占据数、
  右侧总粒子数本征值与该数相同、左侧已接受密度质量定理给出同一数值、归一化
  Slater 态具有单位范数，以及右侧逐模式占据算符具有 `0/1` 本征值。见证
  `ChemRelation.Witness.witness_Result` 在 `K = 2`、`X = Bool`（计数测度）、
  全占模式和两个指示轨道上实例化该桥，并记录右侧交换符号与不相容原理。
  不断言两个完整理论等价、Jordan–Wigner 符号与行列式相位的对齐、一般 Fock
  叠加、自旋分辨连续波函数或物理 Hamilton 量模型。
-/
import Proofs
import Statements
