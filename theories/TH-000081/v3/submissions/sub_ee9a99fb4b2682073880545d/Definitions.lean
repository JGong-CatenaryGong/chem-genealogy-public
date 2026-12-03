/-
  Theory TH-000081 — Alternant-Hydrocarbon Orbital Pairing Theorem (ALTPT)
  交替烃轨道配对定理 — 定义模块 / Definitions module.

  中文（卡片陈述）：设共轭原子分为 A、B 两组，且每条最近邻键都连接 A 与 B。
  在统一 Hückel 模型中，若系数 $c_r$ 满足 $E=\alpha+\lambda\beta$ 的轨道方程，
  则取 $r\in A$ 时 $c'_r=c_r$、$r\in B$ 时 $c'_r=-c_r$，所得系数满足
  $E'=\alpha-\lambda\beta$ 的方程。因此非零 $\lambda$ 能级成对出现为
  $(\alpha+\lambda\beta,\alpha-\lambda\beta)$，$\lambda=0$ 能级与自身配对。
  该定理要求连接图为二部图、位点与键参数统一且重叠为零；含同组内部成键的
  奇元环不适用。

  English (Theory Card): Let the conjugated atoms be partitioned into sets A and B
  such that every nearest-neighbor bond joins A to B. In the uniform Hückel model,
  if coefficients $c_r$ satisfy the orbital equation with $E=\alpha+\lambda\beta$,
  then coefficients $c'_r=c_r$ for $r\in A$ and $c'_r=-c_r$ for $r\in B$ satisfy
  the equation with $E'=\alpha-\lambda\beta$. Hence nonzero $\lambda$ levels occur
  in pairs $(\alpha+\lambda\beta,\alpha-\lambda\beta)$, and any $\lambda=0$ level
  is self-paired. The theorem requires a bipartite connectivity graph, uniform
  site and bond parameters, and zero overlap; odd-membered rings with a bond
  within one subset are excluded.

  This file introduces:
  * `ALTPT.AlternantFramework` — the bipartite carbon framework: a Boolean side
    assignment `side : V → Bool` (true = A, false = B), an undirected bond
    relation, and the hypothesis that every bond joins the two sides;
  * `ALTPT.signMatrix` — the diagonal sign matrix $D$ with $D_{rr}=+1$ on A and
    $D_{rr}=-1$ on B;
  * `ALTPT.huckelMatrixOf` / `ALTPT.huckelMatrix` — the uniform Hückel matrix
    $H=\alpha\mathbf{1}+\beta A$ with zero overlap;
  * `ALTPT.bondAdjacency` — the adjacency matrix $A$ of the bond graph;
  * `ALTPT.secDet`, `ALTPT.IsSecularRoot`, `ALTPT.IsPiEnergy` — the zero-overlap
    secular determinant and the π-energy predicate;
  * `ALTPT.orbitalEquation`, `ALTPT.orbitalSpace`,
    `ALTPT.HasNontrivialOrbital` — the LCAO orbital equation and its solution
    space;
  * concrete frameworks `ALTPT.allylFramework` (a bipartite three-carbon chain)
    and `ALTPT.cyclopropenylHamiltonian` (the non-bipartite three-membered ring
    used as a counterexample), plus the kernel energy convention
    `ALTPT.huckelConvention`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import ChemLean.Kernel.Spectral
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace ALTPT

open Matrix
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The bipartite carbon framework -/

/-- **Alternant (bipartite) carbon framework.**  A finite atom type `V` with
`Fintype` and `DecidableEq`, a Boolean side assignment `side` (`true` = subset
A, `false` = subset B), an undirected nearest-neighbor bond relation `bond`, and
the defining alternant hypothesis `bond_cross`: every bond joins an atom of A
to an atom of B, i.e. `side i ≠ side j`.

The partition is total and disjoint by construction (`side` is a Boolean
function).  Loops are excluded automatically: `bond i i` would force
`side i ≠ side i`.  The structure carries the card's hypotheses explicitly;
`ALTPT.AlternantFramework.bond_irrefl` and the projections `side`, `bond`,
`bond_symm`, `bond_cross` unpack them. -/
structure AlternantFramework (V : Type*) where
  /-- Side assignment: `true` is subset A, `false` is subset B. -/
  side : V → Bool
  /-- Nearest-neighbor bond relation (undirected). -/
  bond : V → V → Prop
  /-- Decidability of the bond relation, needed to build the Hückel matrix. -/
  bondDecidable : DecidableRel bond
  /-- Every bond is undirected: a nearest-neighbor bond joins the same pair of
  atoms in both orders. -/
  bond_symm : ∀ ⦃i j : V⦄, bond i j → bond j i
  /-- The alternant (bipartite) hypothesis: every bond joins A to B. -/
  bond_cross : ∀ ⦃i j : V⦄, bond i j → side i ≠ side j

attribute [instance] AlternantFramework.bondDecidable

namespace AlternantFramework

variable (F : AlternantFramework V)

/-- Membership in subset A: `side r = true`. -/
def inA (r : V) : Prop := F.side r = true

/-- Membership in subset B: `side r = false`. -/
def inB (r : V) : Prop := F.side r = false

omit [Fintype V] [DecidableEq V] in
/-- Every atom lies in exactly one of the two subsets. -/
theorem inA_or_inB (r : V) : F.inA r ∨ F.inB r := by
  unfold inA inB
  cases F.side r <;> simp

omit [Fintype V] [DecidableEq V] in
/-- No atom lies in both subsets. -/
theorem not_inA_and_inB (r : V) : ¬ (F.inA r ∧ F.inB r) := by
  unfold inA inB
  cases F.side r <;> simp

omit [Fintype V] [DecidableEq V] in
/-- The alternant hypothesis in subset language: a bond from A ends in B. -/
theorem bond_from_A_to_B {i j : V} (h : F.bond i j) (hi : F.inA i) : F.inB j := by
  unfold inA inB at *
  have hne : F.side i ≠ F.side j := F.bond_cross h
  have : F.side j = false := by
    cases hj : F.side j
    · rfl
    · exact absurd (hi.trans hj.symm) hne
  exact this

omit [Fintype V] [DecidableEq V] in
/-- The alternant hypothesis in subset language: a bond from B ends in A. -/
theorem bond_from_B_to_A {i j : V} (h : F.bond i j) (hi : F.inB i) : F.inA j := by
  unfold inA inB at *
  have hne : F.side i ≠ F.side j := F.bond_cross h
  have : F.side j = true := by
    cases hj : F.side j
    · exact absurd (hi.trans hj.symm) hne
    · rfl
  exact this

omit [Fintype V] [DecidableEq V] in
/-- There is no bond within one subset. -/
theorem no_bond_within_side {i j : V} (h : F.bond i j) :
    ¬ (F.inA i ∧ F.inA j) ∧ ¬ (F.inB i ∧ F.inB j) := by
  constructor
  · rintro ⟨hi, hj⟩
    have hb : F.inB j := F.bond_from_A_to_B h hi
    exact F.not_inA_and_inB j ⟨hj, hb⟩
  · rintro ⟨hi, hj⟩
    have ha : F.inA j := F.bond_from_B_to_A h hi
    exact F.not_inA_and_inB j ⟨ha, hj⟩

omit [Fintype V] [DecidableEq V] in
/-- The bond graph has no loops.  This follows from the alternant hypothesis. -/
theorem bond_irrefl (i : V) : ¬ F.bond i i := by
  intro h
  exact F.bond_cross h rfl

end AlternantFramework

/-! ### The Hückel matrix, the bond adjacency matrix and the sign matrix -/

omit [Fintype V] in
/-- **Uniform Hückel matrix from a bare bond relation.**  With a common Coulomb
integral $\alpha$ on every atom and a common resonance integral $\beta$ on every
bond, and with zero overlap ($S=\mathbf{1}$),
$$H_{ij} = \begin{cases}
  \alpha, & i = j,\\
  \beta, & i\ne j \text{ and } i,j \text{ bonded},\\
  0, & \text{otherwise}.
\end{cases}$$
This bare version does not require a bipartition; it is used for the
non-bipartite counterexample as well. -/
def huckelMatrixOf (bond : V → V → Prop) [DecidableRel bond] (α β : ℝ) :
    Matrix V V ℝ :=
  fun i j => if i = j then α else if bond i j then β else 0

omit [Fintype V] in
/-- **Uniform Hückel matrix of an alternant framework.**  The card's uniform
Hückel Hamiltonian $H=\alpha\mathbf{1}+\beta A$, where $A$ is the bond
adjacency matrix and the overlap matrix is the identity. -/
def huckelMatrix (F : AlternantFramework V) (α β : ℝ) : Matrix V V ℝ :=
  huckelMatrixOf F.bond α β

omit [Fintype V] in
/-- **Bond adjacency matrix** $A$ of the carbon framework: $A_{ij}=1$ exactly
when `i` and `j` are distinct bonded atoms, and $0$ otherwise.  The uniform
Hückel matrix is $H=\alpha\mathbf{1}+\beta A$. -/
def bondAdjacency (F : AlternantFramework V) : Matrix V V ℝ :=
  huckelMatrixOf F.bond 0 1

omit [Fintype V] in
/-- **Sign function of the bipartition:** $d_r=+1$ for $r\in A$
(`side r = true`) and $d_r=-1$ for $r\in B$ (`side r = false`). -/
def signOn (F : AlternantFramework V) : V → ℝ :=
  fun i => if F.side i = true then (1 : ℝ) else -1

omit [Fintype V] in
/-- **Diagonal sign matrix** $D$ of the bipartition: $D_{rr}=d_r$ with
$d_r=+1$ on A and $d_r=-1$ on B, and all off-diagonal entries zero.
Multiplying LCAO coefficients by $D$ reverses the sign of every coefficient on
subset B. -/
def signMatrix (F : AlternantFramework V) : Matrix V V ℝ :=
  diagonal (signOn F)

/-- **Bond-sign predicate.**  A real function $d$ on the atoms is a sign
assignment for the alternant framework when $d_r^2=1$ on every atom and
$d_i d_j=-1$ on every bond.  The bipartition sign `signOn` is the canonical
example; the pairing theorem only needs such a bond-flipping sign. -/
def IsBondSign (F : AlternantFramework V) (d : V → ℝ) : Prop :=
  (∀ i : V, d i * d i = 1) ∧ ∀ ⦃i j : V⦄, F.bond i j → d i * d j = -1

/-! ### Secular determinant and π-energy predicates -/

omit [Fintype V] in
/-- Entrywise unfolding of the uniform Hückel matrix: $H_{ii}=\alpha$,
$H_{ij}=\beta$ on a bond, and $H_{ij}=0$ otherwise. -/
@[simp] theorem huckelMatrix_apply (F : AlternantFramework V) (α β : ℝ) (i j : V) :
    huckelMatrix F α β i j = if i = j then α else if F.bond i j then β else 0 := rfl

omit [Fintype V] in
/-- Entrywise unfolding of the bond adjacency matrix: diagonal entries are $0$,
bonded off-diagonal entries are $1$, and all other entries are $0$. -/
@[simp] theorem bondAdjacency_apply (F : AlternantFramework V) (i j : V) :
    bondAdjacency F i j = if i = j then 0 else if F.bond i j then 1 else 0 := rfl

omit [Fintype V] in
/-- The diagonal entry of the sign matrix is the sign function $d_r$. -/
@[simp] theorem signMatrix_apply_self (F : AlternantFramework V) (i : V) :
    signMatrix F i i = signOn F i := by
  simp [signMatrix]

/-- **Zero-overlap secular determinant** $\det(H-E\mathbf{1})$.  The overlap
matrix is the identity $S_{ij}=\delta_{ij}$, as required by the card; the
solutions $E$ of $\det(H-E\mathbf{1})=0$ are the Hückel orbital energies. -/
def secDet (M : Matrix V V ℝ) (E : ℝ) : ℝ :=
  (M - E • (1 : Matrix V V ℝ)).det

/-- **Secular root:** $E$ solves $\det(H-E\mathbf{1})=0$. -/
def IsSecularRoot (M : Matrix V V ℝ) (E : ℝ) : Prop :=
  secDet M E = 0

/-- **π orbital energy of a framework:** $E$ is a root of the zero-overlap
secular determinant of the uniform Hückel Hamiltonian. -/
def IsPiEnergy (F : AlternantFramework V) (α β E : ℝ) : Prop :=
  IsSecularRoot (huckelMatrix F α β) E

/-- **LCAO orbital equation** $(H-E\mathbf{1})c=0$, equivalently $Hc=Ec$, for
the coefficient vector $c$ at energy $E$. -/
def orbitalEquation (F : AlternantFramework V) (α β E : ℝ) (c : V → ℝ) : Prop :=
  huckelMatrix F α β *ᵥ c = E • c

/-- **Orbital solution space** at energy $E$: the set of coefficient vectors
satisfying the LCAO orbital equation. -/
def orbitalSpace (F : AlternantFramework V) (α β E : ℝ) : Set (V → ℝ) :=
  {c | orbitalEquation F α β E c}

/-- **Existence of a nontrivial orbital** at energy $E$: a nonzero coefficient
vector solving the LCAO orbital equation. -/
def HasNontrivialOrbital (F : AlternantFramework V) (α β E : ℝ) : Prop :=
  ∃ c : V → ℝ, c ≠ 0 ∧ orbitalEquation F α β E c

/-! ### Kernel convention (shared `ChemLean.Kernel` interface) -/

/-- Energy convention of the Hückel spectrum, expressed with the shared kernel
structure `ChemLean.Kernel.QuantityConvention`: energies are written in one
common energy unit, with $\alpha$ as the site-energy reference and $\beta$ the
common bond integral, and with the zero-overlap secular determinant. -/
def huckelConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "E"
    unit := "common energy unit (α and β in the same unit)"
    reference := "E = α + λ β with S = 1 (zero overlap)" }

/-! ### Concrete frameworks -/

/-- Bond relation of the allyl (three-carbon chain) framework: atoms `0–1` and
`1–2` are bonded, and no other pair is bonded. -/
def allylBond (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

/-- Bipartition of the allyl framework: the terminal atoms `0` and `2` are in
subset A (`true`) and the central atom `1` is in subset B (`false`). -/
def allylSide : Fin 3 → Bool := ![true, false, true]

/-- The allyl framework: a bipartite three-carbon chain with alternating sides
A–B–A.  It is the smallest conjugated chain exhibiting a paired nonzero level
$\alpha\pm\sqrt{2}\beta$ together with a self-paired level $\alpha$. -/
def allylFramework : AlternantFramework (Fin 3) where
  side := allylSide
  bond := allylBond
  bondDecidable := by
    intro i j
    unfold allylBond
    infer_instance
  bond_symm := by
    intro i j h
    unfold allylBond at *
    tauto
  bond_cross := by
    intro i j h
    unfold allylBond at h
    unfold allylSide
    fin_cases i <;> fin_cases j <;> simp_all

/-- The allyl framework uses the side assignment `allylSide`. -/
@[simp] theorem allylFramework_side (i : Fin 3) : allylFramework.side i = allylSide i := rfl

/-- The allyl framework uses the bond relation `allylBond`. -/
@[simp] theorem allylFramework_bond (i j : Fin 3) : allylFramework.bond i j = allylBond i j := rfl

/-- Bond relation of the cyclopropenyl (three-membered ring) framework: every
distinct pair of the three atoms is bonded.  This graph is not bipartite. -/
def cyclopropenylBond (i j : Fin 3) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2)

instance cyclopropenylBond_decidable : DecidableRel cyclopropenylBond := by
  intro i j
  unfold cyclopropenylBond
  infer_instance

/-- Hückel Hamiltonian of the cyclopropenyl ring in the bare uniform model.
The ring admits no alternant bipartition, so it lies outside
`AlternantFramework`; it is used to show that the pairing theorem genuinely
needs the bipartite hypothesis. -/
def cyclopropenylHamiltonian (α β : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  huckelMatrixOf cyclopropenylBond α β

end

end ALTPT
