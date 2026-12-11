/-
  ChemRelation — symbol mapping and bridge premises for the relation between

  * TH-000001 "Born–Oppenheimer Approximation" (`BO`), and
  * TH-000059 "Closed-Shell Density-Matrix Formalism" (`CSDM`).

  The two accepted artifacts live in `Proofs/LeftInterface.lean` (namespace `BO`)
  and `Proofs/RightInterface.lean` (namespace `CSDM`); nothing of theirs is
  redefined here.

  ## What is mapped / 映射内容

  `BO` consumes an abstract clamped-nuclei model: a surface is
  `BO.surface M R n = M.energy R n + M.repulsion R`.  `CSDM` produces a concrete
  closed-shell electronic energy and total molecular energy:

  `CSDM.totalEnergy P H F Vnn = CSDM.electronicEnergy P H F + Vnn`.

  The symbol mapping reads a `CSDM` family indexed by clamped geometry as the
  electronic-energy input of `BO` at one designated state:

  | `BO` object                 | `CSDM` object                                   |
  |-----------------------------|-------------------------------------------------|
  | `BO.Model.energy R n₀`      | `CSDM.electronicEnergy (densityMatrix (C R)) (H R) (F R)` |
  | `BO.Model.repulsion R`      | `Vnn R`                                         |
  | `BO.surface M R n₀`         | `CSDM.totalEnergy … (Vnn R)`                    |
  | `BO.gap M R n₀ m₀`          | difference of two electronic energies           |

  Energies on the left are real quantities in joules, on the right complex
  numbers in one coherent energy unit; the decoding `decode κ` takes the real
  part and multiplies by the conversion factor `κ` (joules per `CSDM` unit).
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

namespace ChemRelation

open BO CSDM
open ChemLean.Kernel

variable {G S : Type*} {n m : ℕ}

/-! ### Symbol mapping / 符号映射 -/

/-- Decoding map (symbol mapping `SM-UNIT`): a complex `CSDM` energy in its
coherent energy unit is read as a `BO` energy quantity in joules; `κ` is the
conversion factor in joules per `CSDM` energy unit and only the real part is kept.

解码映射（符号映射 `SM-UNIT`）：把 `CSDM` 相干能量单位下的复能量读成以焦耳计的 `BO`
能量量；`κ` 为每 `CSDM` 能量单位对应的焦耳数，且只保留实部。 -/
def decode (κ : ℝ) (z : ℂ) : Quantity Dimension.energy := ⟨κ * z.re⟩

/-- Geometry-indexed closed-shell SCF inputs (symbol mapping `SM-DATA`): the
occupied coefficients, the core-Hamiltonian and Fock matrices and the nuclear
repulsion of one closed-shell state at every clamped geometry `R`.

按几何索引的闭壳层 SCF 输入（符号映射 `SM-DATA`）：某个闭壳层态在每个固定核构型 `R`
处的占据系数、核哈密顿矩阵、Fock 矩阵与核排斥能。 -/
structure SCFFamily (G : Type*) (n m : ℕ) where
  /-- Occupied LCAO coefficients $c_{\mu i}(R)$. -/
  C : G → Fin n → Fin m → ℂ
  /-- Core-Hamiltonian matrix $H^{\mathrm{core}}_{\mu\nu}(R)$. -/
  H : G → Fin n → Fin n → ℂ
  /-- Closed-shell Fock matrix $F_{\mu\nu}(R)$. -/
  F : G → Fin n → Fin n → ℂ
  /-- Nuclear repulsion $V_{nn}(R)$. -/
  Vnn : G → ℂ

/-- Closed-shell electronic energy of the family at `R` (the `CSDM` energy of
`CSDM.electronicEnergy` applied to the family). -/
noncomputable def electronicEnergyAt (D : SCFFamily G n m) (R : G) : ℂ :=
  electronicEnergy (densityMatrix (D.C R)) (D.H R) (D.F R)

/-- Total molecular energy of the family at `R` (the `CSDM` energy of
`CSDM.totalEnergy` applied to the family). -/
noncomputable def totalEnergyAt (D : SCFFamily G n m) (R : G) : ℂ :=
  totalEnergy (densityMatrix (D.C R)) (D.H R) (D.F R) (D.Vnn R)

/-! ### Bridge premises / 桥前提 -/

/-- **Bridge premise `BP-IDENT`** (Chinese): at every clamped geometry the `BO`
electronic energy of the designated state `n₀` is the closed-shell electronic
energy of the family, and the `BO` nuclear repulsion is the family's nuclear
repulsion, both decoded through `decode κ`.  This identifies the clamped-nuclei
electronic energy consumed by `BO` with the closed-shell SCF energy produced by
`CSDM`.  It is a modelling identification, kept as an explicit hypothesis.

**桥前提 `BP-IDENT`**：在每个固定核构型处，指定态 `n₀` 的 `BO` 电子能等于该族的闭壳层
电子能，`BO` 核排斥能等于该族的核排斥能，二者都经 `decode κ` 解码。它把 `BO` 所消费的
固定核电子能与 `CSDM` 所产生的闭壳层 SCF 能量等同起来；这是一个建模识别，作为显式假设保留。 -/
def bridgePremise (κ : ℝ) (M : BO.Model G S) (n₀ : S) (D : SCFFamily G n m) : Prop :=
  (∀ R : G, (M.energy R n₀).val = (decode κ (electronicEnergyAt D R)).val) ∧
    (∀ R : G, (M.repulsion R).val = (decode κ (D.Vnn R)).val)

/-- **Bridge premise `BP-HERM`**: the core-Hamiltonian and Fock matrices are
Hermitian at every geometry (`CSDM` takes them as arbitrary inputs).

**桥前提 `BP-HERM`**：核哈密顿矩阵与 Fock 矩阵在每个构型处都是厄米的（`CSDM` 把它们
当作任意输入）。 -/
def hermitianInputs (D : SCFFamily G n m) : Prop :=
  ∀ R : G, IsHermitian (D.H R) ∧ IsHermitian (D.F R)

/-- A closed-shell family together with the basis functions, the overlap matrix
and the `CSDM` conventions and orbital normalisation at every geometry
(symbol mapping `SM-DENSITY`).  `Space` is in `Type` because
`CSDM.DensityConventions` and `CSDM.densityFunction` are stated there. -/
structure DensityFamily (G : Type*) (Space : Type) (n m : ℕ) extends SCFFamily G n m where
  /-- Basis functions $\chi_\mu(\mathbf r;R)$. -/
  chi : Fin n → G → Space → ℂ
  /-- Overlap matrix $S_{\mu\nu}(R)$. -/
  ovl : G → Fin n → Fin n → ℂ
  /-- Explicit `CSDM` integral/overlap conventions at each geometry. -/
  conv : ∀ R : G, DensityConventions (chi · R) (ovl R)
  /-- Occupied orbitals normalised with respect to `ovl R` at each geometry. -/
  normalized : ∀ R : G, OrbitalsNormalized (C R) (ovl R)

/-- Integrated electron density (electron number) of the family at `R`. -/
noncomputable def electronNumber (D : DensityFamily G Space n m) (R : G) : ℂ :=
  (D.conv R).integral (densityFunction (D.chi · R) (densityMatrix (D.C R)))

/-! ### Concrete witness data / 具体见证数据 -/

/-- Second occupied coefficient vector $(0,1)$: basis function 1 is occupied. -/
def witnessC2 : Fin 2 → Fin 1 → ℂ :=
  fun μ _ => if μ = 0 then 0 else 1

/-- Real symmetric core Hamiltonian $\begin{pmatrix}-2&1\\1&-1\end{pmatrix}$. -/
def witnessH : Fin 2 → Fin 2 → ℂ :=
  ![![-2, 1], ![1, -1]]

/-- Fock matrix $\begin{pmatrix}-1&0\\0&1\end{pmatrix}$ of the first closed-shell state. -/
def witnessF : Fin 2 → Fin 2 → ℂ :=
  ![![-1, 0], ![0, 1]]

/-- Fock matrix $\begin{pmatrix}-1&0\\0&-2\end{pmatrix}$ of the second closed-shell state. -/
def witnessF2 : Fin 2 → Fin 2 → ℂ :=
  ![![-1, 0], ![0, -2]]

/-- First closed-shell state (basis function 0 doubly occupied): its electronic
energy is $-3$ and its nuclear repulsion is $1$. -/
noncomputable def witnessFamily1 : SCFFamily Unit 2 1 where
  C := fun _ => CSDM.witnessC
  H := fun _ => witnessH
  F := fun _ => witnessF
  Vnn := fun _ => 1

/-- Second closed-shell state (basis function 1 doubly occupied): its electronic
energy is also $-3$, with the same nuclear repulsion $1$. -/
noncomputable def witnessFamily2 : SCFFamily Unit 2 1 where
  C := fun _ => witnessC2
  H := fun _ => witnessH
  F := fun _ => witnessF2
  Vnn := fun _ => 1

/-- `BO` model at a regular point: state `false` is the first closed-shell state
(electronic energy $-3$), state `true` lies $3$ energy units higher, nuclear
repulsion $1$, unit coupling, mass and $\hbar$. -/
def witnessModelA : BO.Model Unit Bool where
  energy := fun _ s => if s then ⟨0⟩ else ⟨-3⟩
  repulsion := fun _ => ⟨1⟩
  couplingMagnitude := fun _ _ _ => ⟨1⟩
  mass := ⟨1⟩
  hbar := ⟨1⟩
  relevant := fun _ _ _ => True

/-- `BO` model at a crossing point: the two states have equal electronic energy
$-3$ and equal surfaces $-2$, so their adiabatic gap vanishes. -/
def witnessModelB : BO.Model Unit Bool where
  energy := fun _ _ => ⟨-3⟩
  repulsion := fun _ => ⟨1⟩
  couplingMagnitude := fun _ _ _ => ⟨0⟩
  mass := ⟨1⟩
  hbar := ⟨1⟩
  relevant := fun _ _ _ => True

/-- `BO` model whose state space contains only the first closed-shell state: the
`BO` single-surface criterion is vacuous here, whatever the coupling is. -/
def witnessModelS : BO.Model Unit Unit where
  energy := fun _ _ => ⟨-3⟩
  repulsion := fun _ => ⟨1⟩
  couplingMagnitude := fun _ _ _ => ⟨1⟩
  mass := ⟨1⟩
  hbar := ⟨1⟩
  relevant := fun _ _ _ => True

/-- The first closed-shell state together with the accepted `CSDM` witness
conventions (one-point space, all-ones overlap). -/
noncomputable def witnessDensity : DensityFamily Unit Unit 2 1 where
  C := fun _ => CSDM.witnessC
  H := fun _ => witnessH
  F := fun _ => witnessF
  Vnn := fun _ => 1
  chi := fun μ _ => CSDM.witnessChi μ
  ovl := fun _ => CSDM.witnessS
  conv := fun _ => CSDM.witnessConventions
  normalized := fun _ => CSDM.witness_normalized

/-- Boundary data: a non-Hermitian core Hamiltonian $H^{core}=(i)$ in a
one-function basis gives the non-real electronic energy $i$. -/
def badC : Fin 1 → Fin 1 → ℂ :=
  fun _ _ => 1

/-- Non-Hermitian core Hamiltonian $(i)$. -/
def badH : Fin 1 → Fin 1 → ℂ :=
  fun _ _ => Complex.I

/-- Zero Fock matrix of the boundary data. -/
def badF : Fin 1 → Fin 1 → ℂ :=
  fun _ _ => 0

/-- The boundary data as a family: its core Hamiltonian is not Hermitian and its
electronic energy $i$ is not real. -/
noncomputable def badFamily : SCFFamily Unit 1 1 where
  C := fun _ => badC
  H := fun _ => badH
  F := fun _ => badF
  Vnn := fun _ => 0

end ChemRelation
