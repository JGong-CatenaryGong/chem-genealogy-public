/-
  ChemRelation — symbol mapping and bridge premises for the relation between

  * TH-000054 "LCAO Molecular-Orbital Theory and Bond Order" (`LCAO`), and
  * TH-000062 "Mulliken Population Analysis" (`Mulliken`).

  ## What this file defines / 本文件内容

  Symbol mapping (定义层面的符号映射):

  * `ChemRelation.occOf` — an LCAO spin-slot table read as a real Mulliken occupation,
    $n_i = $ `LCAO.occupation (slots i)` (the left counts electrons in naturals, the right
    takes nonnegative reals);
  * `ChemRelation.toMulliken` — the `Mulliken.PopulationModel` carried by an LCAO model:
    the secular solutions `coeff μ i` are the LCAO coefficients, `S` is the overlap matrix,
    `occ i = occOf (slots i)`, and the LCAO expansion supplies the density matrix
    $P_{\mu\nu}=\sum_i n_i c_{\mu i}c_{\nu i}$ of the right.

  Bridge premises (显式桥前提,Lean 假设):

  * `ChemRelation.bridgePremise` — BP-S and BP-NORM: the overlap matrix is symmetric with
    unit diagonal (normalized atomic orbitals) and every molecular orbital is normalized in
    the overlap metric. Neither premise is a statement of the left artifact.
  * `ChemRelation.LCAOModel` — an LCAO model satisfying them; its `secular` field is the left
    theory's own equation, its `labels`/`slots` fields the left theory's occupation table.
  * `ChemRelation.SymDiatomic` — the symmetric (homonuclear) two-AO regime, plus the two
    regime premises BP-ORDER and BP-LOWER (see the docstrings).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.FinCases

open scoped BigOperators

namespace ChemRelation

open ChemLean.Kernel

/-- Symbol mapping `LCAO.occupation` → `occ`: the number of occupied spin slots of one
spatial orbital, read as a real Mulliken occupation number $n_i$. -/
def occOf (slots : Bool → Bool) : ℝ := (LCAO.occupation slots : ℝ)

/-- Symbol mapping: the occupations of an LCAO filling table, read as Mulliken occupations. -/
def occupations {m : ℕ} (slots : Fin m → Bool → Bool) : Fin m → ℝ :=
  fun i => occOf (slots i)

/-- Symbol mapping `LCAO.electrons` → real electron counts per orbital kind. -/
def bondingElectrons {m : ℕ} (labels : Fin m → LCAO.Kind) (slots : Fin m → Bool → Bool) : ℝ :=
  (LCAO.electrons labels slots .bonding : ℝ)

/-- Antibonding electron count as a real number. -/
def antibondingElectrons {m : ℕ} (labels : Fin m → LCAO.Kind) (slots : Fin m → Bool → Bool) : ℝ :=
  (LCAO.electrons labels slots .antibonding : ℝ)

/-- Nonbonding electron count as a real number. -/
def nonbondingElectrons {m : ℕ} (labels : Fin m → LCAO.Kind) (slots : Fin m → Bool → Bool) : ℝ :=
  (LCAO.electrons labels slots .nonbonding : ℝ)

/-- The left theory's diatomic bond order of a filling table, `LCAO.bondOrder` applied to the
bonding and antibonding electron counts. -/
noncomputable def bondOrderOf {m : ℕ} (labels : Fin m → LCAO.Kind) (slots : Fin m → Bool → Bool) :
    Quantity Dimension.dimensionless :=
  LCAO.bondOrder (LCAO.electrons labels slots .bonding) (LCAO.electrons labels slots .antibonding)

/-- **Bridge premises BP-S and BP-NORM.** The overlap matrix of the LCAO model is symmetric
with unit diagonal (normalized atomic orbitals), and every molecular orbital is normalized in
the overlap metric, $\sum_{\mu\nu}c_{\mu i}c_{\nu i}S_{\mu\nu}=1$. These are exactly the fields
`overlap_symm`, `overlap_diag` and `orbital_normalized` of `Mulliken.PopulationModel`; the left
artifact assumes none of them (its secular theorem allows an arbitrary commutative ring and an
arbitrary matrix `S`). -/
def bridgePremise {n m : ℕ} (S : Fin n → Fin n → ℝ) (coeff : Fin n → Fin m → ℝ) : Prop :=
  (∀ μ ν, S μ ν = S ν μ) ∧ (∀ μ, S μ μ = 1) ∧
    (∀ i, ∑ μ, ∑ ν, coeff μ i * coeff ν i * S μ ν = 1)

/-- An LCAO molecular-orbital model whose data satisfy the bridge premises.

* `H`, `S`, `energy`, `coeff`: the left theory's Hamiltonian, overlap matrix, orbital energies
  and secular solutions (`LCAO.Secular` holds for every orbital);
* `labels`, `slots`: the left theory's classification and Pauli filling table;
* `atomOf`, `nuclearCharge`: the atom assignment and nuclear charges that the right theory
  adds (the left artifact has no atoms);
* `bridge`: BP-S and BP-NORM. -/
structure LCAOModel (n m : ℕ) (Atom : Type*) [Fintype Atom] [DecidableEq Atom] where
  H : Fin n → Fin n → ℝ
  S : Fin n → Fin n → ℝ
  energy : Fin m → ℝ
  coeff : Fin n → Fin m → ℝ
  labels : Fin m → LCAO.Kind
  slots : Fin m → Bool → Bool
  atomOf : Fin n → Atom
  nuclearCharge : Atom → ℝ
  secular : ∀ i, LCAO.Secular H S (energy i) (fun μ => coeff μ i)
  bridge : bridgePremise S coeff

/-- Symbol mapping: the Mulliken population model carried by an LCAO model. The coefficient
column `fun μ => L.coeff μ i` of the secular solution is the LCAO expansion of orbital $i$;
it is the coefficient column of the Mulliken density matrix. -/
def toMulliken {n m : ℕ} {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (L : LCAOModel n m Atom) : Mulliken.PopulationModel (Fin n) (Fin m) Atom :=
  Mulliken.ofData L.coeff (occupations L.slots) L.S L.atomOf L.nuclearCharge
    L.bridge.1 L.bridge.2.1 L.bridge.2.2
    (fun i => Nat.cast_nonneg (LCAO.occupation (L.slots i)))

/-- Symmetric (homonuclear) two-AO Hamiltonian $\begin{pmatrix}a&b\\b&a\end{pmatrix}$. -/
def symH (a b : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun μ ν => if μ = ν then a else b

/-- Symmetric two-AO overlap matrix $\begin{pmatrix}1&s\\s&1\end{pmatrix}$. -/
def symS (s : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun μ ν => if μ = ν then 1 else s

/-- Entry $(PS)_{01}$ of the Mulliken contraction $PS$: the off-diagonal analogue of
`Mulliken.psDiagonalOf`, built from the right theory's density matrix and overlap matrix. -/
def psOffDiagonalOf {m : ℕ} (coeff : Fin 2 → Fin m → ℝ) (occ : Fin m → ℝ)
    (S : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ ν, Mulliken.densityMatrixOf coeff occ 0 ν * S ν 1

/-- Mulliken overlap population $q_{AB}=2\,P_{01}\,S_{10}$ between the two atoms of the
two-AO model (the off-diagonal part of the gross population that the Mulliken convention
splits equally between the two atoms). -/
def overlapPopulationOf {m : ℕ} (coeff : Fin 2 → Fin m → ℝ) (occ : Fin m → ℝ)
    (S : Fin 2 → Fin 2 → ℝ) : ℝ :=
  2 * Mulliken.densityMatrixOf coeff occ 0 1 * S 1 0

/-- The symmetric (homonuclear) two-AO regime of the LCAO model: orbital $0$ carries the
label `bonding`, orbital $1$ the label `antibonding`, and the two atomic orbitals sit on two
distinct atoms (`two_atoms`).

* `secular_b`, `secular_a`: the left theory's secular equation for both orbitals;
* `bridge`: BP-S and BP-NORM;
* `ordered` (BP-ORDER): $b<a\,s$. With BP-NORM it implies that a normalized solution is either
  symmetric with energy below the diagonal element $a$, or antisymmetric with energy above it
  (`ChemRelation.secular_classification`), i.e. the symmetric combination is the lower-energy
  solution of the symmetric secular problem;
* `bonding_lower` (BP-LOWER): the orbital labelled `bonding` is the lower-energy one,
  $E_0<E_1$. Together with `ordered` this forces the labelled-bonding orbital to be the
  symmetric solution and the labelled-antibonding orbital the antisymmetric one
  (`ChemRelation.pattern_of_bonding_lower`). -/
structure SymDiatomic (Atom : Type*) [Fintype Atom] [DecidableEq Atom] where
  a : ℝ
  b : ℝ
  s : ℝ
  energy : Fin 2 → ℝ
  coeff : Fin 2 → Fin 2 → ℝ
  slots : Fin 2 → Bool → Bool
  atomOf : Fin 2 → Atom
  nuclearCharge : Atom → ℝ
  secular_b : LCAO.Secular (symH a b) (symS s) (energy 0) (fun μ => coeff μ 0)
  secular_a : LCAO.Secular (symH a b) (symS s) (energy 1) (fun μ => coeff μ 1)
  bridge : bridgePremise (symS s) coeff
  ordered : b < a * s
  bonding_lower : energy 0 < energy 1
  two_atoms : Function.Injective atomOf

/-- The labels of the symmetric diatomic regime. -/
def diatomicLabels : Fin 2 → LCAO.Kind := fun i => if i = 0 then .bonding else .antibonding

/-- Exchanges the bonding and antibonding labels. The left theory takes these labels as
supplied data (`LCAO.Kind`); the Mulliken model does not mention them. -/
def swapKind : LCAO.Kind → LCAO.Kind
  | .bonding => .antibonding
  | .antibonding => .bonding
  | .nonbonding => .nonbonding

/-- The LCAO model with the bonding and antibonding labels exchanged; it has exactly the same
coefficients, occupations, overlap matrix, atoms and nuclear charges. -/
def swapLabels {n m : ℕ} {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (L : LCAOModel n m Atom) : LCAOModel n m Atom where
  __ := L
  labels := fun i => swapKind (L.labels i)

/-- The symmetric diatomic regime read as an LCAO model. -/
def toLCAO {Atom : Type*} [Fintype Atom] [DecidableEq Atom] (D : SymDiatomic Atom) :
    LCAOModel 2 2 Atom where
  H := symH D.a D.b
  S := symS D.s
  energy := D.energy
  coeff := D.coeff
  labels := diatomicLabels
  slots := D.slots
  atomOf := D.atomOf
  nuclearCharge := D.nuclearCharge
  secular := by
    intro i
    fin_cases i
    · exact D.secular_b
    · exact D.secular_a
  bridge := D.bridge

/-! ### Basic facts about the symmetric two-AO matrices / 对称双轨道矩阵的基本事实 -/

theorem symH_symm (a b : ℝ) (μ ν : Fin 2) : symH a b μ ν = symH a b ν μ := by
  unfold symH
  by_cases h : μ = ν
  · subst h; simp
  · have h' : ¬ ν = μ := fun e => h e.symm
    simp [h, h']

theorem symS_symm (s : ℝ) (μ ν : Fin 2) : symS s μ ν = symS s ν μ := by
  unfold symS
  by_cases h : μ = ν
  · subst h; simp
  · have h' : ¬ ν = μ := fun e => h e.symm
    simp [h, h']

theorem symS_diag (s : ℝ) (μ : Fin 2) : symS s μ μ = 1 := by simp [symS]

/-! ### Concrete witness data / 具体见证数据 -/

/-- Both spin slots occupied. -/
def bothSlots : Bool → Bool := fun _ => true

/-- No spin slot occupied. -/
def noSlots : Bool → Bool := fun _ => false

/-- Coefficients of the H₂ minimal model: orbital $0$ is $(\tfrac58,\tfrac58)$ and orbital $1$
is $(\tfrac56,-\tfrac56)$. -/
noncomputable def h2Coeff : Fin 2 → Fin 2 → ℝ :=
  fun μ i => if i = 0 then 5 / 8 else if μ = 0 then 5 / 6 else -5 / 6

/-- Orbital energies of the H₂ minimal model, $-\tfrac{75}{64}$ and $-\tfrac{25}{36}$. -/
noncomputable def h2Energy : Fin 2 → ℝ := fun i => if i = 0 then -75 / 64 else -25 / 36

/-- Filling table of the H₂ minimal model: the bonding orbital is doubly occupied, the
antibonding orbital is empty. -/
def h2Slots : Fin 2 → Bool → Bool := fun i => if i = 0 then bothSlots else noSlots

/-- The symmetric orbital solves the left theory's secular equation of the H₂ model. -/
theorem h2SecularB :
    LCAO.Secular (symH (-1) (-1 / 2)) (symS (7 / 25)) (h2Energy 0) (fun μ => h2Coeff μ 0) := by
  intro μ
  simp only [LCAO.residual]
  fin_cases μ <;> norm_num [Fin.sum_univ_two, symH, symS, h2Coeff, h2Energy]

/-- The antisymmetric orbital solves the left theory's secular equation of the H₂ model. -/
theorem h2SecularA :
    LCAO.Secular (symH (-1) (-1 / 2)) (symS (7 / 25)) (h2Energy 1) (fun μ => h2Coeff μ 1) := by
  intro μ
  simp only [LCAO.residual]
  fin_cases μ <;> norm_num [Fin.sum_univ_two, symH, symS, h2Coeff, h2Energy]

/-- Both orbitals of the H₂ model are normalized in the overlap metric (BP-NORM). -/
theorem h2Normalized : ∀ i, ∑ μ, ∑ ν, h2Coeff μ i * h2Coeff ν i * symS (7 / 25) μ ν = 1 := by
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_two, symS, h2Coeff]

/-- The H₂ minimal model: a homonuclear two-AO system with $a=-1$, $b=-\tfrac12$,
$s=\tfrac7{25}$; the symmetric orbital $(\tfrac58,\tfrac58)$ of energy $-\tfrac{75}{64}$ is
labelled bonding and doubly occupied, the antisymmetric orbital $(\tfrac56,-\tfrac56)$ of
energy $-\tfrac{25}{36}$ is labelled antibonding and empty; each atom carries nuclear charge $1$. -/
noncomputable def h2Model : SymDiatomic (Fin 2) where
  a := -1
  b := -1 / 2
  s := 7 / 25
  energy := h2Energy
  coeff := h2Coeff
  slots := h2Slots
  atomOf := id
  nuclearCharge := fun _ => 1
  secular_b := h2SecularB
  secular_a := h2SecularA
  bridge := ⟨fun _ _ => symS_symm _ _ _, fun _ => symS_diag _ _, h2Normalized⟩
  ordered := by norm_num
  bonding_lower := by
    simp only [h2Energy]
    norm_num
  two_atoms := Function.injective_id

/-- The He₂ minimal model: the same orbitals as `h2Model`, both doubly occupied, and nuclear
charge $2$ on each atom. -/
noncomputable def he2Model : SymDiatomic (Fin 2) where
  __ := h2Model
  slots := fun _ => bothSlots
  nuclearCharge := fun _ => 2

/-- Orthogonal-AO Hamiltonian of the asymmetric witness. -/
noncomputable def asymH : Fin 2 → Fin 2 → ℝ :=
  fun μ ν => if μ = ν then (if μ = 0 then 4 else 9 / 4) else -3

/-- The identity overlap matrix of the asymmetric witness. -/
noncomputable def asymS : Fin 2 → Fin 2 → ℝ := fun μ ν => if μ = ν then 1 else 0

/-- Coefficients of the asymmetric witness: orbital $0$ is $(\tfrac35,\tfrac45)$ and orbital
$1$ is $(\tfrac45,-\tfrac35)$. -/
noncomputable def asymCoeff : Fin 2 → Fin 2 → ℝ :=
  fun μ i => if i = 0 then (if μ = 0 then 3 / 5 else 4 / 5)
    else (if μ = 0 then 4 / 5 else -3 / 5)

/-- Orbital energies of the asymmetric witness, $0$ and $\tfrac{25}{4}$. -/
noncomputable def asymEnergy : Fin 2 → ℝ := fun i => if i = 0 then 0 else 25 / 4

/-- Both orbitals of the asymmetric witness solve the left theory's secular equation. -/
theorem asymSecular : ∀ i, LCAO.Secular asymH asymS (asymEnergy i) (fun μ => asymCoeff μ i) := by
  intro i
  fin_cases i
  · intro μ
    simp only [LCAO.residual]
    fin_cases μ <;> norm_num [Fin.sum_univ_two, asymH, asymS, asymCoeff, asymEnergy]
  · intro μ
    simp only [LCAO.residual]
    fin_cases μ <;> norm_num [Fin.sum_univ_two, asymH, asymS, asymCoeff, asymEnergy]

/-- Both orbitals of the asymmetric witness are normalized (BP-NORM). -/
theorem asymNormalized : ∀ i, ∑ μ, ∑ ν, asymCoeff μ i * asymCoeff ν i * asymS μ ν = 1 := by
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_two, asymS, asymCoeff]

theorem asymS_symm (μ ν : Fin 2) : asymS μ ν = asymS ν μ := by
  unfold asymS
  by_cases h : μ = ν
  · subst h; simp
  · have h' : ¬ ν = μ := fun e => h e.symm
    simp [h, h']

/-- An asymmetric two-AO model with the same labels and filling table as `h2Model` (orbital
$0$, labelled bonding, doubly occupied; orbital $1$, labelled antibonding, empty). -/
noncomputable def asymModel : LCAOModel 2 2 (Fin 2) where
  H := asymH
  S := asymS
  energy := asymEnergy
  coeff := asymCoeff
  labels := diatomicLabels
  slots := h2Slots
  atomOf := id
  nuclearCharge := fun _ => 1
  secular := asymSecular
  bridge := ⟨fun _ _ => asymS_symm _ _, fun μ => by simp [asymS], asymNormalized⟩

end ChemRelation
