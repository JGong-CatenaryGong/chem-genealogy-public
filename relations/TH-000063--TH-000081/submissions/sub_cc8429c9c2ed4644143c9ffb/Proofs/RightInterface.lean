/-
  Source-annotated interface copy — Theory TH-000081 v3
  (Alternant-Hydrocarbon Orbital Pairing Theorem / 交替烃轨道配对定理);
  namespace `ALTPT`.
  theory_no: TH-000081
  version: 3
  submission_id: sub_ee9a99fb4b2682073880545d
  repo_path: theories/TH-000081/v3/submissions/sub_ee9a99fb4b2682073880545d
  repo_commit: 6b8b762e5f3e455e89e43add081a4aa91497ff9a

  This file is a verbatim concatenation of the accepted artifact's
  `Definitions.lean`, `Proofs/Basic.lean`, `Proofs/Examples.lean`, `Statements.lean` (declaration names,
  signatures, definition bodies and proof texts preserved).  Only the
  module-level `import` lines were lifted to the top of this file and the
  artifact-local imports `import Definitions`, `import Proofs.Basic`, `import Proofs`
  were dropped because the source modules form one interface module here.  Each source module's body is
  wrapped in its own `section`, so file-scoped `variable` declarations
  expire exactly where they did in the original module.  No declaration
  is altered.
-/
import ChemLean.Kernel.Spectral
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Real.Sqrt

section RightInterfacePart0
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

end RightInterfacePart0

section RightInterfacePart1
/-
  Theory TH-000081 — Alternant-Hydrocarbon Orbital Pairing Theorem (ALTPT)
  交替烃轨道配对定理 — 代数核心 / Algebraic core.

  中文：本模块证明配对定理的代数机制。二部符号矩阵 $D$（在 A 上取 $+1$、
  在 B 上取 $-1$）满足 $DHD=\alpha\mathbf{1}-\beta A=H(\alpha,-\beta)$，其中
  $H(\alpha,\beta)=\alpha\mathbf{1}+\beta A$ 是统一 Hückel 矩阵。由此系数
  向量在 $r\in B$ 上反号后，能量从 $E$ 变为 $2\alpha-E$；这是关于 $\alpha$
  的反射。等价地，$\lambda$ 能级成对为 $(\alpha+\lambda\beta,\alpha-\lambda\beta)$。

  English: This module proves the algebraic mechanism of the pairing theorem.
  The bipartition sign matrix $D$ ($+1$ on A, $-1$ on B) satisfies
  $DHD=\alpha\mathbf{1}-\beta A=H(\alpha,-\beta)$, where
  $H(\alpha,\beta)=\alpha\mathbf{1}+\beta A$ is the uniform Hückel matrix.
  Consequently, flipping the sign of the coefficients on $B$ reflects the energy
  $E$ to $2\alpha-E$; this is a reflection about $\alpha$.  Equivalently, the
  $\lambda$ levels pair as $(\alpha+\lambda\beta,\alpha-\lambda\beta)$.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

namespace ALTPT

open Matrix
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The bipartition sign is a bond-flipping sign -/

/-- The sign function satisfies $d_r^2=1$ on every atom. -/
theorem signOn_sq (F : AlternantFramework V) (i : V) : signOn F i * signOn F i = 1 := by
  unfold signOn
  split <;> norm_num

/-- The sign function flips sign across every bond: $d_i d_j=-1$ whenever
`i` and `j` are bonded. -/
theorem signOn_mul_of_bond (F : AlternantFramework V) {i j : V} (hb : F.bond i j) :
    signOn F i * signOn F j = -1 := by
  unfold signOn
  have h := F.bond_cross hb
  cases hi : F.side i <;> cases hj : F.side j <;> simp_all

/-- The bipartition sign `signOn` is a bond sign in the sense of
`ALTPT.IsBondSign`. -/
theorem signMatrix_isBondSign (F : AlternantFramework V) : IsBondSign F (signOn F) :=
  ⟨signOn_sq F, fun _ _ hb => signOn_mul_of_bond F hb⟩

/-! ### Diagonal matrices built from a bond sign -/

/-- A diagonal matrix whose entries square to one is an involution. -/
theorem diagonal_diag_sq (d : V → ℝ) (hd : ∀ i, d i * d i = 1) :
    diagonal d * diagonal d = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [hd]
  · simp [hij]

/-- Multiplication by the diagonal matrix of a bond sign preserves the
coefficient vector after two applications. -/
theorem diagonal_mulVec_involutive (d : V → ℝ) (hd : ∀ i, d i * d i = 1) (v : V → ℝ) :
    diagonal d *ᵥ (diagonal d *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, diagonal_diag_sq d hd, Matrix.one_mulVec]

/-- **Diagonal conjugation of the Hückel matrix.**  If $d$ is a bond sign
(`IsBondSign`), then conjugating the uniform Hückel matrix by `diagonal d`
replaces $\beta$ by $-\beta$:
$$\operatorname{diag}(d)\,H(\alpha,\beta)\,\operatorname{diag}(d)=H(\alpha,-\beta).$$
This is the algebraic heart of the alternant pairing theorem. -/
theorem diagonal_conj_huckel (F : AlternantFramework V) (d : V → ℝ)
    (hd : IsBondSign F d) (α β : ℝ) :
    diagonal d * huckelMatrix F α β * diagonal d = huckelMatrix F α (-β) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [huckelMatrix_apply, huckelMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
    calc (d i * α) * d i = α * (d i * d i) := by ring
      _ = α := by rw [hd.1 i]; ring
  · by_cases hb : F.bond i j
    · simp [hij, hb]
      calc (d i * β) * d j = β * (d i * d j) := by ring
        _ = -β := by rw [hd.2 hb]; ring
    · simp [hij, hb]

/-! ### The Hückel matrix at `-β` and conjugation by the sign matrix -/

/-- The Hückel matrix at $-\beta$ is the reflection of the Hückel matrix at
$\beta$ about $\alpha$:
$$H(\alpha,-\beta)=2\alpha\,\mathbf{1}-H(\alpha,\beta).$$
Equivalently, every matrix entry except the bond integral is unchanged, and the
bond integral changes sign. -/
theorem hneg (F : AlternantFramework V) (α β : ℝ) :
    huckelMatrix F α (-β) = (2 * α) • (1 : Matrix V V ℝ) - huckelMatrix F α β := by
  ext i j
  rw [huckelMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
    ring
  · by_cases hb : F.bond i j <;> simp [hij, hb]

/-- **Conjugation by the bipartition sign matrix.**  With $D$ the diagonal sign
matrix of the alternant framework,
$$D\,H(\alpha,\beta)\,D = H(\alpha,-\beta).$$ -/
theorem hconj (F : AlternantFramework V) (α β : ℝ) :
    signMatrix F * huckelMatrix F α β * signMatrix F = huckelMatrix F α (-β) := by
  simpa [signMatrix] using
    diagonal_conj_huckel F (signOn F) (signMatrix_isBondSign F) α β

/-- The sign matrix is an involution: $D^2=\mathbf{1}$. -/
theorem signMatrix_mul_self (F : AlternantFramework V) :
    signMatrix F * signMatrix F = 1 := by
  simpa [signMatrix] using diagonal_diag_sq (signOn F) (signOn_sq F)

/-- Multiplication by the sign matrix is an involution on coefficient vectors:
$D(Dc)=c$. -/
theorem signMatrix_mulVec_involutive (F : AlternantFramework V) (c : V → ℝ) :
    signMatrix F *ᵥ (signMatrix F *ᵥ c) = c := by
  simpa [signMatrix] using diagonal_mulVec_involutive (signOn F) (signOn_sq F) c

/-- **The paired coefficients.**  The coefficient vector $c'=Dc$ has entries
$$c'_r=\begin{cases}c_r, & r\in A,\\ -c_r, & r\in B,\end{cases}$$
i.e. exactly the sign reversal on subset B stated in the Theory Card. -/
theorem signMatrix_mulVec_apply (F : AlternantFramework V) (c : V → ℝ) (i : V) :
    (signMatrix F *ᵥ c) i = if F.side i = true then c i else -c i := by
  have hdiag : (signMatrix F *ᵥ c) i = signOn F i * c i := by
    rw [signMatrix]
    simp only [Matrix.mulVec, Matrix.diagonal_apply, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg (Ne.symm hj)]
      simp
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hdiag]
  unfold signOn
  by_cases h : F.side i = true <;> simp [h]

/-! ### The orbital pairing theorem -/

/-- From the conjugation identity, the sign matrix satisfies
$H(\alpha,\beta)D = D\,H(\alpha,-\beta)$. -/
theorem mul_signMatrix_eq (F : AlternantFramework V) (α β : ℝ) :
    huckelMatrix F α β * signMatrix F = signMatrix F * huckelMatrix F α (-β) := by
  have h := congrArg (fun M => signMatrix F * M) (hconj F α β)
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, signMatrix_mul_self, Matrix.one_mul] at h

/-- **Coefficient pairing at the level of energies.**  If the coefficient vector
$c$ satisfies the LCAO orbital equation at energy $E$,
$H(\alpha,\beta)c=Ec$, then its sign reversal $Dc$ satisfies the orbital
equation at the reflected energy $2\alpha-E$. -/
theorem orbital_pairing_energy (F : AlternantFramework V) (α β E : ℝ) (c : V → ℝ)
    (hc : huckelMatrix F α β *ᵥ c = E • c) :
    huckelMatrix F α β *ᵥ (signMatrix F *ᵥ c) = (2 * α - E) • (signMatrix F *ᵥ c) := by
  have h1 : huckelMatrix F α β *ᵥ (signMatrix F *ᵥ c)
      = (huckelMatrix F α β * signMatrix F) *ᵥ c := by
    rw [Matrix.mulVec_mulVec]
  rw [h1, mul_signMatrix_eq F α β]
  rw [← Matrix.mulVec_mulVec]
  have h2 : huckelMatrix F α (-β) *ᵥ c = (2 * α - E) • c := by
    rw [hneg F α β, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hc, ← sub_smul]
  rw [h2, Matrix.mulVec_smul]

/-- **The pairing is an equivalence of orbital spaces.**  For every coefficient
vector $c$, the orbital equation at energy $E$ holds if and only if the sign
reversal $Dc$ satisfies the orbital equation at $2\alpha-E$.  Because $D^2=1$,
this is a bijection between the two solution spaces. -/
theorem orbital_pairing_iff_energy (F : AlternantFramework V) (α β E : ℝ) (c : V → ℝ) :
    huckelMatrix F α β *ᵥ c = E • c ↔
      huckelMatrix F α β *ᵥ (signMatrix F *ᵥ c) = (2 * α - E) • (signMatrix F *ᵥ c) := by
  constructor
  · intro h
    exact orbital_pairing_energy F α β E c h
  · intro h
    have h' := orbital_pairing_energy F α β (2 * α - E) (signMatrix F *ᵥ c) h
    have hD := signMatrix_mulVec_involutive F c
    have hsc : 2 * α - (2 * α - E) = E := by ring
    rw [hD, hsc] at h'
    exact h'

/-- **Alternant orbital pairing theorem (card form, coefficients).**
Let the conjugated atoms be partitioned into A and B with every bond joining A
to B, and let $H(\alpha,\beta)=\alpha\mathbf{1}+\beta A$ be the uniform Hückel
matrix with zero overlap.  If the coefficients $c_r$ satisfy the orbital
equation at $E=\alpha+\lambda\beta$, then the coefficients
$c'_r=c_r$ on A and $c'_r=-c_r$ on B satisfy the orbital equation at
$E'=\alpha-\lambda\beta$. -/
theorem orbital_pairing (F : AlternantFramework V) (α β lam : ℝ) (c : V → ℝ)
    (hc : huckelMatrix F α β *ᵥ c = (α + lam * β) • c) :
    huckelMatrix F α β *ᵥ (signMatrix F *ᵥ c) = (α - lam * β) • (signMatrix F *ᵥ c) := by
  have h := orbital_pairing_energy F α β (α + lam * β) c hc
  have hsc : 2 * α - (α + lam * β) = α - lam * β := by ring
  rwa [hsc] at h

/-- **Card form of the pairing equivalence**: the coefficient equation at
$E=\alpha+\lambda\beta$ holds if and only if the sign-reversed coefficients
satisfy it at $E'=\alpha-\lambda\beta$. -/
theorem orbital_pairing_iff (F : AlternantFramework V) (α β lam : ℝ) (c : V → ℝ) :
    huckelMatrix F α β *ᵥ c = (α + lam * β) • c ↔
      huckelMatrix F α β *ᵥ (signMatrix F *ᵥ c) = (α - lam * β) • (signMatrix F *ᵥ c) := by
  have h := orbital_pairing_iff_energy F α β (α + lam * β) c
  have hsc : 2 * α - (α + lam * β) = α - lam * β := by ring
  rwa [hsc] at h

/-- **Nontrivial orbitals pair up.**  A nonzero coefficient vector solving the
orbital equation at energy $E$ exists if and only if one exists at the
reflected energy $2\alpha-E$.  The witness map is $c\mapsto Dc$, and it
preserves nonvanishing because $D$ is an involution. -/
theorem exists_nontrivial_orbital_pairing (F : AlternantFramework V) (α β E : ℝ) :
    HasNontrivialOrbital F α β E ↔ HasNontrivialOrbital F α β (2 * α - E) := by
  constructor
  · rintro ⟨c, hc, hE⟩
    refine ⟨signMatrix F *ᵥ c, ?_, (orbital_pairing_iff_energy F α β E c).mp hE⟩
    intro hzero
    apply hc
    have h := congrArg (fun v => signMatrix F *ᵥ v) hzero
    simpa [signMatrix_mulVec_involutive F c] using h
  · rintro ⟨c, hc, hE⟩
    have hEq := (orbital_pairing_iff_energy F α β (2 * α - E) c).mp hE
    have hsc : 2 * α - (2 * α - E) = E := by ring
    rw [hsc] at hEq
    refine ⟨signMatrix F *ᵥ c, ?_, hEq⟩
    intro hzero
    apply hc
    have h := congrArg (fun v => signMatrix F *ᵥ v) hzero
    simpa [signMatrix_mulVec_involutive F c] using h

/-! ### Spectral pairing of the secular determinant -/

/-- The square of the determinant of the sign matrix is one. -/
theorem signMatrix_det_mul_self (F : AlternantFramework V) :
    (signMatrix F).det * (signMatrix F).det = 1 := by
  rw [← Matrix.det_mul, signMatrix_mul_self, Matrix.det_one]

/-- Conjugation by the sign matrix leaves the determinant unchanged. -/
theorem det_signMatrix_conj (F : AlternantFramework V) (M : Matrix V V ℝ) :
    (signMatrix F * M * signMatrix F).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have h := signMatrix_det_mul_self F
  calc (signMatrix F).det * M.det * (signMatrix F).det
      = ((signMatrix F).det * (signMatrix F).det) * M.det := by ring
    _ = M.det := by rw [h, one_mul]

/-- Conjugation by the sign matrix leaves the zero-overlap secular determinant
unchanged at every energy. -/
theorem secDet_signMatrix_conj (F : AlternantFramework V)
    (M : Matrix V V ℝ) (E : ℝ) :
    secDet (signMatrix F * M * signMatrix F) E = secDet M E := by
  unfold secDet
  have hm : signMatrix F * (M - E • (1 : Matrix V V ℝ)) * signMatrix F
      = signMatrix F * M * signMatrix F - E • (1 : Matrix V V ℝ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, signMatrix_mul_self]
  rw [← hm]
  exact det_signMatrix_conj F (M - E • (1 : Matrix V V ℝ))

/-- The secular determinant of $H(\alpha,-\beta)$ agrees with that of
$H(\alpha,\beta)$ at every energy. -/
theorem secDet_huckel_neg_beta (F : AlternantFramework V) (α β E : ℝ) :
    secDet (huckelMatrix F α (-β)) E = secDet (huckelMatrix F α β) E := by
  rw [← hconj F α β]
  exact secDet_signMatrix_conj F (huckelMatrix F α β) E

/-- **Reflection symmetry of the secular determinant.**
$$\det\bigl(H(\alpha,\beta)-(\alpha-\lambda\beta)\mathbf{1}\bigr)
  =(-1)^{|V|}\det\bigl(H(\alpha,\beta)-(\alpha+\lambda\beta)\mathbf{1}\bigr).$$
The exponent is the number of conjugated atoms.  For the zero set this means the
$\pi$ orbital energies are symmetric about $\alpha$. -/
theorem secDet_reflection (F : AlternantFramework V) (α β lam : ℝ) :
    secDet (huckelMatrix F α β) (α - lam * β)
      = (-1 : ℝ) ^ Fintype.card V * secDet (huckelMatrix F α β) (α + lam * β) := by
  rw [← secDet_huckel_neg_beta F α β (α - lam * β)]
  unfold secDet
  have hmat : huckelMatrix F α (-β) - (α - lam * β) • (1 : Matrix V V ℝ)
      = - (huckelMatrix F α β - (α + lam * β) • (1 : Matrix V V ℝ)) := by
    rw [hneg F α β]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · simp [hij]
  rw [hmat, Matrix.det_neg]

/-- **π-energy pairing theorem.**  If $E=\alpha+\lambda\beta$ is a $\pi$ orbital
energy (a root of the zero-overlap secular determinant), then
$E'=\alpha-\lambda\beta$ is also a $\pi$ orbital energy, and conversely.  Hence
nonzero $\lambda$ levels occur in pairs symmetric about $\alpha$; a $\lambda=0$
level is fixed by the pairing. -/
theorem piEnergy_pairing (F : AlternantFramework V) (α β lam : ℝ) :
    IsPiEnergy F α β (α + lam * β) ↔ IsPiEnergy F α β (α - lam * β) := by
  unfold IsPiEnergy IsSecularRoot
  rw [secDet_reflection F α β lam]
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))

/-- A nonzero $\lambda$ with nonzero bond integral gives two distinct paired
levels: $\alpha+\lambda\beta\ne\alpha-\lambda\beta$. -/
theorem paired_levels_ne (F : AlternantFramework V) (α β lam : ℝ)
    (h : lam * β ≠ 0) : α + lam * β ≠ α - lam * β := by
  intro hEq
  apply h
  linarith

/-- The pairing fixes exactly the levels with $\lambda\beta=0$; in particular
every $\lambda=0$ level is self-paired. -/
theorem pairing_fixed_iff (F : AlternantFramework V) (α β lam : ℝ) :
    α + lam * β = α - lam * β ↔ lam * β = 0 := by
  constructor <;> intro h <;> linarith

/-! ### Consistency with the Hückel matrix structure -/

/-- The uniform Hückel matrix is the sum of the site-energy term and the
bond-adjacency term: $H=\alpha\mathbf{1}+\beta A$. -/
theorem huckelMatrix_eq_alpha_one_add_beta_bondAdjacency (F : AlternantFramework V)
    (α β : ℝ) :
    huckelMatrix F α β = α • (1 : Matrix V V ℝ) + β • bondAdjacency F := by
  ext i j
  rw [huckelMatrix_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, bondAdjacency_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hb : F.bond i j <;> simp [hij, hb]

/-- The uniform Hückel matrix is symmetric, because the bond relation is
undirected and the site and bond parameters are uniform. -/
theorem huckelMatrix_transpose (F : AlternantFramework V) (α β : ℝ) :
    (huckelMatrix F α β)ᵀ = huckelMatrix F α β := by
  ext i j
  rw [Matrix.transpose_apply, huckelMatrix_apply, huckelMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : ¬ j = i := fun h => hij h.symm
    by_cases hb : F.bond i j
    · have hb' : F.bond j i := F.bond_symm hb
      simp [hij, hji, hb, hb']
    · have hb' : ¬ F.bond j i := fun h => hb (F.bond_symm h)
      simp [hij, hji, hb, hb']

/-- The Hückel matrix is a symmetric matrix. -/
theorem huckelMatrix_isSymm (F : AlternantFramework V) (α β : ℝ) :
    (huckelMatrix F α β).IsSymm :=
  huckelMatrix_transpose F α β

/-! ### Determinant roots versus nontrivial orbital vectors -/

/-- A matrix has zero determinant exactly when it annihilates a nonzero vector.
This is the standard linear-algebra bridge between the secular determinant and
the existence of a nontrivial LCAO coefficient vector. -/
theorem isSecularRoot_iff_exists_nontrivial (M : Matrix V V ℝ) (E : ℝ) :
    IsSecularRoot M E ↔ ∃ c : V → ℝ, c ≠ 0 ∧ M *ᵥ c = E • c := by
  unfold IsSecularRoot secDet
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨c, hc, hmul⟩
    refine ⟨c, hc, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact sub_eq_zero.mp hmul
  · rintro ⟨c, hc, hmul⟩
    refine ⟨c, hc, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact sub_eq_zero.mpr hmul

/-- The determinant-level and vector-level notions of a $\pi$ orbital energy
agree: `IsPiEnergy` holds exactly when a nonzero LCAO coefficient vector solves
the orbital equation. -/
theorem isPiEnergy_iff_exists_nontrivialOrbital (F : AlternantFramework V)
    (α β E : ℝ) :
    IsPiEnergy F α β E ↔ HasNontrivialOrbital F α β E :=
  isSecularRoot_iff_exists_nontrivial (huckelMatrix F α β) E

end

end ALTPT

end RightInterfacePart1

section RightInterfacePart2
/-
  Theory TH-000081 — Alternant-Hydrocarbon Orbital Pairing Theorem (ALTPT)
  交替烃轨道配对定理 — 具体实例与非平凡性检查 / Concrete instances and
  non-triviality checks.

  中文：本模块给出三个具体检验。
  * 烯丙基（三碳链）是二部图 A–B–A，其零重叠久期行列式分解为
    $(\alpha-E)\bigl((\alpha-E)^2-2\beta^2\bigr)$，能级为
    $\alpha+\sqrt2\beta,\ \alpha,\ \alpha-\sqrt2\beta$；显式系数向量
    $(1,\sqrt2,1)$ 在 $B$ 上反号后成为 $(1,-\sqrt2,1)$，能量从
    $\alpha+\sqrt2\beta$ 变为 $\alpha-\sqrt2\beta$，而 $\alpha$ 能级自配对。
  * 环丙烯基（三元环）不是二部图：不存在把三个原子分成两组且每条键都跨组的
    分划，因此配对定理不适用。
  * 在环丙烯基的裸 Hückel 模型中，$E=2$（取 $\alpha=0,\beta=1$）是久期根，
    但配对能级 $E=-2$ 不是，这直接说明二部性假设不可去掉。

  English: This module provides three concrete checks.
  * Allyl (a three-carbon chain) is bipartite A–B–A.  Its zero-overlap secular
    determinant factors as $(\alpha-E)\bigl((\alpha-E)^2-2\beta^2\bigr)$, with
    levels $\alpha+\sqrt2\beta$, $\alpha$, $\alpha-\sqrt2\beta$.  The explicit
    coefficient vector $(1,\sqrt2,1)$ becomes $(1,-\sqrt2,1)$ after the sign
    reversal on $B$, moving the energy from $\alpha+\sqrt2\beta$ to
    $\alpha-\sqrt2\beta$, while the $\alpha$ level is self-paired.
  * Cyclopropenyl (a three-membered ring) is not bipartite: no partition of the
    three atoms into two sides puts every bond across the cut, so the pairing
    theorem does not apply.
  * In the bare Hückel model of cyclopropenyl, $E=2$ (with $\alpha=0,\beta=1$)
    is a secular root but the paired level $E=-2$ is not, which directly shows
    that the bipartite hypothesis cannot be dropped.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

namespace ALTPT

open Matrix
open scoped BigOperators

noncomputable section

/-! ### Allyl: the smallest chain with a paired nonzero level -/

/-- **Secular determinant of allyl.**  For the three-carbon chain with the
uniform Hückel parameters,
$$\det\bigl(H-E\mathbf{1}\bigr)=(\alpha-E)\bigl((\alpha-E)^2-2\beta^2\bigr).$$ -/
theorem allyl_secDet (α β E : ℝ) :
    secDet (huckelMatrix allylFramework α β) E
      = (α - E) * ((α - E) ^ 2 - 2 * β ^ 2) := by
  rw [secDet, Matrix.det_fin_three]
  simp [allylFramework, allylBond, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  ring

/-- **Allyl π energies.**  The π orbital energies of the allyl chain are exactly
$\alpha+\sqrt2\beta$, $\alpha$ and $\alpha-\sqrt2\beta$. -/
theorem allyl_isPiEnergy_iff (α β E : ℝ) :
    IsPiEnergy allylFramework α β E ↔
      E = α + Real.sqrt 2 * β ∨ E = α ∨ E = α - Real.sqrt 2 * β := by
  unfold IsPiEnergy IsSecularRoot
  rw [allyl_secDet]
  have hfac : (α - E) * ((α - E) ^ 2 - 2 * β ^ 2)
      = (α - E) * ((α - E - Real.sqrt 2 * β) * (α - E + Real.sqrt 2 * β)) := by
    have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h : (α - E) ^ 2 - (Real.sqrt 2 * β) ^ 2
        = (α - E - Real.sqrt 2 * β) * (α - E + Real.sqrt 2 * β) := by ring
    rw [← h, mul_pow, hs]
  constructor
  · intro h
    rw [hfac] at h
    rcases mul_eq_zero.mp h with h0 | hbc
    · right; left; linarith
    · rcases mul_eq_zero.mp hbc with h1 | h2
      · right; right; linarith
      · left; linarith
  · rintro (rfl | rfl | rfl) <;> rw [hfac] <;> ring

/-- Explicit LCAO coefficient vector of the allyl orbital at
$E=\alpha+\sqrt2\beta$: $(c_0,c_1,c_2)=(1,\sqrt2,1)$. -/
def allylWitnessVector : Fin 3 → ℝ := ![1, Real.sqrt 2, 1]

@[simp] theorem allylWitnessVector_zero : allylWitnessVector 0 = 1 := rfl

@[simp] theorem allylWitnessVector_one : allylWitnessVector 1 = Real.sqrt 2 := rfl

@[simp] theorem allylWitnessVector_two : allylWitnessVector 2 = 1 := rfl

/-- **Allyl witness equation.**  The vector $(1,\sqrt2,1)$ satisfies the LCAO
orbital equation at $E=\alpha+\sqrt2\beta$. -/
theorem allyl_witness_equation (α β : ℝ) :
    huckelMatrix allylFramework α β *ᵥ allylWitnessVector
      = (α + Real.sqrt 2 * β) • allylWitnessVector := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  funext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, allylBond]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, allylBond]
    ring_nf
    rw [hs]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, allylBond]
    ring

/-- The allyl witness vector is nonzero. -/
theorem allyl_witness_nontrivial : allylWitnessVector ≠ (0 : Fin 3 → ℝ) := by
  intro h
  have h0 := congrFun h 0
  simp [allylWitnessVector] at h0

/-- The paired coefficient vector of the allyl witness has central entry
$-\sqrt2$: the sign reversal acts nontrivially. -/
theorem allyl_pairedVector_one :
    (signMatrix allylFramework *ᵥ allylWitnessVector) 1 = -Real.sqrt 2 := by
  rw [signMatrix_mulVec_apply]
  simp [allylFramework, allylSide, allylWitnessVector]

/-- **Allyl pairing witness.**  The paired vector is a genuine LCAO orbital at
the reflected energy $E'=\alpha-\sqrt2\beta$. -/
theorem allyl_orbital_pairing_witness (α β : ℝ) :
    huckelMatrix allylFramework α β *ᵥ (signMatrix allylFramework *ᵥ allylWitnessVector)
      = (α - Real.sqrt 2 * β) • (signMatrix allylFramework *ᵥ allylWitnessVector) :=
  orbital_pairing allylFramework α β (Real.sqrt 2) allylWitnessVector
    (allyl_witness_equation α β)

/-- The sign matrix of allyl is not the identity matrix: it equals $-1$ in the
central diagonal entry. -/
theorem allyl_signMatrix_diag_one :
    signMatrix allylFramework 1 1 = -1 := by
  simp [signMatrix, signOn, allylFramework, allylSide]

/-- The sign-reversal map of allyl is not the identity on coefficient vectors. -/
theorem allyl_signMatrix_ne_one :
    signMatrix allylFramework ≠ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro h
  have h11 : signMatrix allylFramework 1 1 = 1 := congrFun (congrFun h 1) 1
  rw [allyl_signMatrix_diag_one] at h11
  norm_num at h11

/-- The partner of the allyl witness vector is different from the witness
vector, so the pairing produces a genuinely distinct orbital. -/
theorem allyl_signMatrix_mulVec_ne_witness :
    signMatrix allylFramework *ᵥ allylWitnessVector ≠ allylWitnessVector := by
  intro h
  have h1 := congrFun h 1
  rw [signMatrix_mulVec_apply] at h1
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  simp [allylFramework, allylSide, allylWitnessVector] at h1
  linarith

/-- The allyl $\pi$ energies at $\alpha\pm\sqrt2\beta$ are both present,
illustrating the nonzero-$\lambda$ pair with $\lambda=\sqrt2$. -/
theorem allyl_piEnergy_pair_concrete (α β : ℝ) :
    IsPiEnergy allylFramework α β (α + Real.sqrt 2 * β) ∧
      IsPiEnergy allylFramework α β (α - Real.sqrt 2 * β) := by
  constructor
  · rw [allyl_isPiEnergy_iff]; exact Or.inl rfl
  · rw [allyl_isPiEnergy_iff]; exact Or.inr (Or.inr rfl)

/-- The allyl $\alpha$ level is self-paired: it is the $\lambda=0$ level. -/
theorem allyl_piEnergy_self_paired (α β : ℝ) :
    IsPiEnergy allylFramework α β α := by
  rw [allyl_isPiEnergy_iff]
  exact Or.inr (Or.inl rfl)

/-- The abstract $\pi$-energy pairing theorem specialized to allyl with
$\lambda=\sqrt2$. -/
theorem allyl_piEnergy_pairing (α β : ℝ) :
    IsPiEnergy allylFramework α β (α + Real.sqrt 2 * β) ↔
      IsPiEnergy allylFramework α β (α - Real.sqrt 2 * β) :=
  piEnergy_pairing allylFramework α β (Real.sqrt 2)

/-! ### Kernel spectral-model instantiation (allyl spectrum) -/

/-- Energy ladder of the allyl anion/cation π system, listed in the standard
$\beta<0$ order: $E_0=\alpha+\sqrt2\beta$, $E_1=\alpha$,
$E_2=\alpha-\sqrt2\beta$, with the ground level repeated above. -/
def allylEnergy (α β : ℝ) : ℕ → ℝ
  | 0 => α + Real.sqrt 2 * β
  | 1 => α
  | 2 => α - Real.sqrt 2 * β
  | _ => α + Real.sqrt 2 * β

/-- The allyl π spectrum as the shared kernel structure
`ChemLean.Kernel.SpectralModel`, for the standard Hückel sign convention
$\beta<0$ (bonding orbital lowest). -/
def allylSpectralModel (α β : ℝ) (hβ : β < 0) : ChemLean.Kernel.SpectralModel where
  energy := allylEnergy α β
  ground_le := by
    intro n
    have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    match n with
    | 0 => simp [allylEnergy]
    | 1 =>
        simp only [allylEnergy]
        nlinarith
    | 2 =>
        simp only [allylEnergy]
        nlinarith
    | _ + 3 => simp [allylEnergy]

/-- The kernel `SpectralModel` energy at level 2 is the upper paired level
$\alpha-\sqrt2\beta$. -/
theorem allylSpectralModel_energy_two (α β : ℝ) (hβ : β < 0) :
    (allylSpectralModel α β hβ).energy 2 = α - Real.sqrt 2 * β := rfl

/-- The kernel `SpectralModel` ground level is $\alpha+\sqrt2\beta$, the lower
of the two nonzero paired levels under $\beta<0$. -/
theorem allylSpectralModel_energy_zero (α β : ℝ) (hβ : β < 0) :
    (allylSpectralModel α β hβ).energy 0 = α + Real.sqrt 2 * β := rfl

/-! ### Cyclopropenyl: the non-bipartite counterexample -/

/-- **Secular determinant of cyclopropenyl.**
$$\det\bigl(H-E\mathbf{1}\bigr)=(\alpha-E)^3-3\beta^2(\alpha-E)+2\beta^3.$$ -/
theorem cyclopropenyl_secDet (α β E : ℝ) :
    secDet (cyclopropenylHamiltonian α β) E
      = (α - E) ^ 3 - 3 * β ^ 2 * (α - E) + 2 * β ^ 3 := by
  rw [secDet, Matrix.det_fin_three]
  simp [cyclopropenylHamiltonian, huckelMatrixOf, cyclopropenylBond,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  ring

/-- For $\alpha=0$, $\beta=1$ the value $E=2$ is a secular root of
cyclopropenyl (the LUMO-like level of the triangle). -/
theorem cyclopropenyl_two_isEnergy :
    IsSecularRoot (cyclopropenylHamiltonian 0 1) 2 := by
  unfold IsSecularRoot
  rw [cyclopropenyl_secDet]
  norm_num

/-- The paired level $E=-2$ is **not** a secular root of cyclopropenyl. -/
theorem cyclopropenyl_neg_two_not_energy :
    ¬ IsSecularRoot (cyclopropenylHamiltonian 0 1) (-2) := by
  unfold IsSecularRoot
  rw [cyclopropenyl_secDet]
  norm_num

/-- **The pairing theorem fails for the non-bipartite ring.**  With
$\alpha=0$, $\beta=1$ and $\lambda=2$, the level $\alpha+\lambda\beta=2$ is an
energy but $\alpha-\lambda\beta=-2$ is not.  This shows that the bipartite
hypothesis is essential. -/
theorem cyclopropenyl_pairing_fails :
    IsSecularRoot (cyclopropenylHamiltonian 0 1) (0 + 2 * 1) ∧
      ¬ IsSecularRoot (cyclopropenylHamiltonian 0 1) (0 - 2 * 1) := by
  constructor
  · simpa using cyclopropenyl_two_isEnergy
  · simpa using cyclopropenyl_neg_two_not_energy

/-- **Cyclopropenyl admits no alternant bipartition.**  There is no Boolean
side assignment of the three ring atoms for which every bond joins different
sides; hence the ring is excluded from the theorem's model class, exactly as
the Theory Card states for odd-membered rings with a bond inside one subset. -/
theorem cyclopropenyl_not_bipartite :
    ¬ ∃ side : Fin 3 → Bool, ∀ i j : Fin 3, cyclopropenylBond i j → side i ≠ side j := by
  rintro ⟨side, h⟩
  have h01 : side 0 ≠ side 1 := h 0 1 (by simp [cyclopropenylBond])
  have h12 : side 1 ≠ side 2 := h 1 2 (by simp [cyclopropenylBond])
  have h20 : side 2 ≠ side 0 := h 2 0 (by simp [cyclopropenylBond])
  cases h0 : side 0 <;> cases h1 : side 1 <;> cases h2 : side 2 <;> simp_all

end

end ALTPT

end RightInterfacePart2

section RightInterfacePart3
/-
  Theory TH-000081 — Alternant-Hydrocarbon Orbital Pairing Theorem (ALTPT)
  交替烃轨道配对定理 — 卡片级陈述 / Card-level statements.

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

  This module states the Theory Card in terms of the definitions of
  `Definitions.lean`, with proofs supplied by `Proofs.Basic` and
  `Proofs.Examples`.  The primary declaration is
  `ALTPT.alternant_orbital_pairing`, the coefficient-level pairing statement.
  本模块把 Theory Card 陈述为 `Definitions.lean` 中的定义，证明来自
  `Proofs.Basic` 与 `Proofs.Examples`。主声明为
  `ALTPT.alternant_orbital_pairing`，即系数层面的配对陈述。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

namespace ALTPT

open Matrix

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Coefficient-level pairing (primary statement) -/

/-- **Alternant orbital pairing theorem (card statement, coefficients).**
Let `F` be an alternant framework: the conjugated atoms are partitioned by
`F.side` into A (`side = true`) and B (`side = false`), and every nearest-neighbor
bond joins A to B (`F.bond_cross`).  Let $H(\alpha,\beta)=\alpha\mathbf{1}+\beta A$
be the uniform Hückel matrix with zero overlap.  If the coefficients $c_r$
satisfy the orbital equation at $E=\alpha+\lambda\beta$, and $c'_r=c_r$ on A while
$c'_r=-c_r$ on B, then the coefficients $c'_r$ satisfy the orbital equation at
$E'=\alpha-\lambda\beta$.

This is exactly the Theory Card's coefficient statement; the hypothesis
`hc'` records the sign rule on the two subsets. -/
theorem alternant_orbital_pairing (F : AlternantFramework V) (α β lam : ℝ)
    (c c' : V → ℝ)
    (hc' : ∀ r : V, c' r = if F.side r = true then c r else -c r)
    (hc : huckelMatrix F α β *ᵥ c = (α + lam * β) • c) :
    huckelMatrix F α β *ᵥ c' = (α - lam * β) • c' := by
  have hc'_eq : c' = signMatrix F *ᵥ c := by
    funext r
    rw [hc' r, signMatrix_mulVec_apply]
  rw [hc'_eq]
  exact orbital_pairing F α β lam c hc

/-- **Card statement, converse form.**  Under the same sign rule, the paired
orbital equation at $E'=\alpha-\lambda\beta$ holds if and only if the original
equation at $E=\alpha+\lambda\beta$ holds.  Because the sign reversal is an
involution, the coefficient spaces at the two energies are in bijection. -/
theorem alternant_orbital_pairing_iff (F : AlternantFramework V) (α β lam : ℝ)
    (c c' : V → ℝ)
    (hc' : ∀ r : V, c' r = if F.side r = true then c r else -c r) :
    (huckelMatrix F α β *ᵥ c = (α + lam * β) • c) ↔
      (huckelMatrix F α β *ᵥ c' = (α - lam * β) • c') := by
  have hc'_eq : c' = signMatrix F *ᵥ c := by
    funext r
    rw [hc' r, signMatrix_mulVec_apply]
  rw [hc'_eq]
  exact orbital_pairing_iff F α β lam c

/-! ### Spectral-level pairing -/

/-- **Card statement, spectral form.**  If $E=\alpha+\lambda\beta$ is a $\pi$
orbital energy (a root of the zero-overlap secular determinant), then so is
$E'=\alpha-\lambda\beta$, and conversely.  Nonzero $\lambda$ levels therefore
occur in pairs symmetric about $\alpha$. -/
theorem alternant_piEnergy_pairing (F : AlternantFramework V) (α β lam : ℝ) :
    IsPiEnergy F α β (α + lam * β) ↔ IsPiEnergy F α β (α - lam * β) :=
  piEnergy_pairing F α β lam

/-- **Card statement, determinant form.**  The secular determinants at the two
paired energies are related by
$\det(H-(\alpha-\lambda\beta)\mathbf{1})
 =(-1)^{|V|}\det(H-(\alpha+\lambda\beta)\mathbf{1})$,
so their zero sets coincide. -/
theorem alternant_spectral_determinant_reflection (F : AlternantFramework V)
    (α β lam : ℝ) :
    secDet (huckelMatrix F α β) (α - lam * β)
      = (-1 : ℝ) ^ Fintype.card V * secDet (huckelMatrix F α β) (α + lam * β) :=
  secDet_reflection F α β lam

/-- **Card statement, pairing dichotomy.**  If $\lambda=0$ the level is
self-paired, $\alpha+0\cdot\beta=\alpha-0\cdot\beta$.  If $\lambda\ne0$ and
$\beta\ne0$, the two levels of the pair are distinct:
$\alpha+\lambda\beta\ne\alpha-\lambda\beta$. -/
theorem alternant_lambda_pairing_dichotomy (F : AlternantFramework V) (α β lam : ℝ) :
    (lam = 0 → α + lam * β = α - lam * β) ∧
      (lam ≠ 0 → β ≠ 0 → α + lam * β ≠ α - lam * β) := by
  constructor
  · intro h
    simp [h]
  · intro hlam hβ
    exact paired_levels_ne F α β lam (mul_ne_zero hlam hβ)

/-- **Card statement, nonzero paired levels are distinct.**  A nonzero
$\lambda$ and nonzero bond integral give two different paired levels. -/
theorem alternant_nonzero_levels_distinct (F : AlternantFramework V) (α β lam : ℝ)
    (hlam : lam ≠ 0) (hβ : β ≠ 0) :
    α + lam * β ≠ α - lam * β :=
  paired_levels_ne F α β lam (mul_ne_zero hlam hβ)

/-- **Card statement, $\lambda=0$ levels are self-paired.**  The level
$E=\alpha$ is fixed by the reflection $E\mapsto2\alpha-E$, i.e.
$\alpha+0\cdot\beta=\alpha-0\cdot\beta$. -/
theorem alternant_zero_level_self_paired (F : AlternantFramework V) (α β : ℝ) :
    α + 0 * β = α - 0 * β := by
  ring

/-! ### Consistency with the two presentations of the model -/

/-- **Card statement, uniform parameters and zero overlap.**  The Hückel matrix
is exactly $H=\alpha\mathbf{1}+\beta A$, where $A$ is the bond adjacency matrix,
so the site energy $\alpha$ is uniform over all atoms, the bond integral $\beta$
is uniform over all bonds, and the overlap matrix is the identity. -/
theorem alternant_uniform_model (F : AlternantFramework V) (α β : ℝ) :
    huckelMatrix F α β = α • (1 : Matrix V V ℝ) + β • bondAdjacency F :=
  huckelMatrix_eq_alpha_one_add_beta_bondAdjacency F α β

/-- **Card statement, bipartite connectivity.**  The bond sign matrix $D$ is
the identity on the diagonal up to a sign and reverses every bond:
$D\,H(\alpha,\beta)\,D=H(\alpha,-\beta)$.  This is the structural content of
"every bond joins A to B". -/
theorem alternant_sign_conjugation (F : AlternantFramework V) (α β : ℝ) :
    signMatrix F * huckelMatrix F α β * signMatrix F = huckelMatrix F α (-β) :=
  hconj F α β

/-! ### Scope checks tied to the card's exclusions -/

/-- **Odd-membered rings are excluded.**  The cyclopropenyl bond graph admits no
alternant bipartition, so the theorem's hypothesis cannot be met for that ring.
This is the card's exclusion of odd-membered rings with a bond inside one
subset, stated for the three-membered ring. -/
theorem alternant_odd_ring_excluded :
    ¬ ∃ side : Fin 3 → Bool, ∀ i j : Fin 3, cyclopropenylBond i j → side i ≠ side j :=
  cyclopropenyl_not_bipartite

/-- **The pairing conclusion fails without bipartiteness.**  In the bare Hückel
model of cyclopropenyl ($\alpha=0$, $\beta=1$), the level $2$ is a secular root
but the reflected level $-2$ is not, so the card's bipartite hypothesis is
essential and the theorem is not vacuous. -/
theorem alternant_pairing_fails_outside_scope :
    IsSecularRoot (cyclopropenylHamiltonian 0 1) (0 + 2 * 1) ∧
      ¬ IsSecularRoot (cyclopropenylHamiltonian 0 1) (0 - 2 * 1) :=
  cyclopropenyl_pairing_fails

end

end ALTPT

end RightInterfacePart3
