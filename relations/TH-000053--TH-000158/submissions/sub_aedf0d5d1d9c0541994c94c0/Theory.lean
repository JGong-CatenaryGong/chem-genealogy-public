import Proofs

/-!
# ChemRelation — theory document

`conditionalComposition` between TH-000053 (Hartree–Fock SCF) and TH-000158
(quantum harmonic oscillator ladder operators).

A concrete HF model is built on the HOE number-basis state space with one
occupied orbital, zero Coulomb/exchange mean field, and the HOE Hamiltonian as
one-electron operator. The HOE number basis gives explicit Fock eigenvectors,
the complete HOE spectrum classifies all Fock eigenvalues, and the HOE spacing
theorem gives the eigenvalue spacing.
-/

namespace ChemRelation

/-- Bundle of the relation results and the concrete witness. -/
structure Bundle where
  result : ResultStatement
  witness : witnessStatement

/-- All fields are supplied by checked theorems in `Proofs.lean`. -/
def bundle : Bundle :=
  { result := Result
    witness := witness }

/-- Bilingual summary of the relation and its boundary. -/
def theory_summary : String :=
  "在共享的算符/本征方程框架内证明 `conditionalComposition`：把右端 TH-000158 的数基系数空间 " ++
  "`HOE.State = ℕ → ℂ` 视为实向量空间，并把谐振子哈密顿量 `HOE.hamiltonian c` 看作实线性自同态 " ++
  "`hoeHamiltonianLin c`。定义单占据、零库仑/交换平均场的 HF 模型 " ++
  "`hoeHFModelAt c v`（`occ={()}`、`J=K=0`、占据轨道 `HOE.basis v`、单电子部分 `hoeHamiltonianLin c`）。" ++
  "因为平均场为零，左端 Fock 算符就是 `hoeHamiltonianLin c`；右端 `HOE.hamiltonian_basis` 给出 Fock 本征方程 " ++
  "`fock basis v = E_v • basis v`，`HOE.spectrum_eq_energy` 给出所有非零 Fock 本征值的完整分类 " ++
  "`E = E_v`，`HOE.energy_spacing` 给出相邻本征值差为 `c`。因此每个 `v` 的 `hoeHFModelAt c v` 都是 Fock 解，" ++
  "且其占据轨道是自洽 SCF 不动点（`selfConsistent`）。见证取 `c=1`、`v=0,1`：Fock 本征值分别为 `1/2` 与 `3/2`，" ++
  "间距为 `1`。该关系只在零平均场、单占据轨道的具体 HF 实例中成立，不声称一般 Hartree–Fock 的 Fock 方程由 HOE 求解，" ++
  "不涉及真实库仑/交换相互作用或 HF 变分能量上界；右端谱定理也只在数基系数模型中成立。" ++
  " / A `conditionalComposition` is proved in the shared operator/eigen-equation framework: regard the " ++
  "right TH-000158 number-basis coefficient space `HOE.State = ℕ → ℂ` as a real vector space and the " ++
  "oscillator Hamiltonian `HOE.hamiltonian c` as the real-linear endomorphism `hoeHamiltonianLin c`. " ++
  "Define the one-occupied-orbital, zero-mean-field HF model `hoeHFModelAt c v` (`occ={()}`, `J=K=0`, " ++
  "occupied orbital `HOE.basis v`, one-electron part `hoeHamiltonianLin c`). Because the mean field vanishes, " ++
  "the left Fock operator is exactly `hoeHamiltonianLin c`; the right `HOE.hamiltonian_basis` yields the Fock " ++
  "eigen-equation `fock basis v = E_v • basis v`, `HOE.spectrum_eq_energy` gives the complete classification " ++
  "`E = E_v` of nonzero Fock eigenvalues, and `HOE.energy_spacing` gives consecutive eigenvalue spacing `c`. " ++
  "Hence each `hoeHFModelAt c v` is a Fock solution and its occupied orbital is a self-consistent SCF fixed point " ++
  "(`selfConsistent`). The witness `c=1`, `v=0,1` has Fock eigenvalues `1/2` and `3/2` with spacing `1`. The relation " ++
  "holds only in this specific zero-mean-field, one-occupied-orbital HF instance; it does not claim that general " ++
  "Hartree–Fock Fock equations are solved by HOE, does not cover real Coulomb/exchange interactions or the HF " ++
  "variational energy bound, and the right spectral theorem itself holds only in the number-basis coefficient model."

end ChemRelation
