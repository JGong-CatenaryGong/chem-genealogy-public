/-
  Theory TH-000002 — Conical Intersection (锥形交叉)
  Definitions module / 定义模块.

  Theory Card (statement_zh / 中文卡片陈述):
  对依赖核坐标的实对称二态哈密顿量 $H=\begin{pmatrix}a&b\\b&d\end{pmatrix}$，
  本征值为 $(a+d)/2 \pm \sqrt{((a-d)/2)^2+b^2}$，能隙为
  $\sqrt{(a-d)^2+4b^2}$。因此能隙等于零当且仅当 $a=d$ 且 $b=0$。该结论只是
  所声明二态模型的代数简并条件，并不自动给出所有分子交叉的分类，也不声称每个
  交叉都是锥形交叉。

  Theory Card (statement_en):
  For a real symmetric two-state Hamiltonian $H=\begin{pmatrix}a&b\\b&d\end{pmatrix}$
  depending on nuclear coordinates, its eigenvalues are
  $(a+d)/2 \pm \sqrt{((a-d)/2)^2+b^2}$, hence the energy gap is
  $\sqrt{(a-d)^2+4b^2}$. Therefore the gap vanishes if and only if $a=d$ and
  $b=0$. This is an algebraic degeneracy condition for the declared two-state
  model; it does not by itself classify all molecular intersections or assert
  that every crossing is conical.

  What this module fixes / 本模块固定的模型:
  * `hamiltonian` — the real symmetric matrix
    $H=\begin{pmatrix}a&b\\b&d\end{pmatrix}$ indexed by `Fin 2`; the ordered basis
    is the two electronic states, taken orthonormal, so $b$ is a real coupling
    matrix element (an energy, not an angular frequency).
  * `meanEnergy`, `eigenSqrt`, `upperEigenvalue`, `lowerEigenvalue` — the closed
    forms $(a+d)/2$, $\sqrt{((a-d)/2)^2+b^2}$ and $(a+d)/2\pm$ that square root.
  * `gap` — the energy gap $\lambda_+-\lambda_-$ (the nonnegative difference
    between the upper and lower surface).
  * `charDet` — the characteristic determinant $\det(\lambda I-H)$, and
    `IsEigenvalue` — the spectral predicate "there is a nonzero real eigenvector
    of $H$ with eigenvalue $\lambda$".  Both are used to connect the closed forms
    to the actual eigenvalues of the matrix, rather than to assume them.
  * `splittingGap` — the same gap written in the two splitting coordinates
    $x=(a-d)/2$ and $y=b$, i.e. $2\sqrt{x^2+y^2}$; this exhibits the algebraic
    conical structure of the declared model.
  * `TwoStateSurface` — a Hamiltonian wh`se entries $a,b,d$ are real functions
    of a nuclear-coordinate parameter $x:X$; no topology, differentiability or
    Born–Oppenheimer approximation is assumed.  `degeneracySet` is its set of
    degenerate nuclear geometries.
  * `spectralModel` — the two-level spectrum packaged in the shared kernel
    structure `ChemLean.Kernel.SpectralModel` (ground level $\lambda_-$, first
    excited level $\lambda_+$), which is the only kernel object used here.

  Scope / 范围: everything below is the algebra of the declared real symmetric
  two-state model.  No claim is made about molecular electronic structure,
  nonadiabatic dynamics, or the classification of general intersections; see
  `report.json` (`limitations`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Kernel module imported: `ChemLean.Kernel.Spectral`.
-/
import ChemLean.Kernel.Spectral
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Set.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace CI

open ChemLean.Kernel Matrix

/-! ### The real symmetric two-state Hamiltonian -/

/-- The real symmetric two-state Hamiltonian
$$H=\begin{pmatrix}a&b\\b&d\end{pmatrix},$$
with real diagonal energies `a`, `d` and real coupling `b`, written in the
ordered orthonormal basis of the two electronic states. -/
def hamiltonian (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b; b, d]

/-- The mean diagonal energy $(a+d)/2$. -/
noncomputable def meanEnergy (a d : ℝ) : ℝ :=
  (a + d) / 2

/-- The square-root term $\sqrt{((a-d)/2)^2+b^2}$ appearing in both
eigenvalues. -/
noncomputable def eigenSqrt (a b d : ℝ) : ℝ :=
  Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)

/-- The upper eigenvalue
$$\lambda_+=\frac{a+d}{2}+\sqrt{\left(\frac{a-d}{2}\right)^2+b^2}.$$ -/
noncomputable def upperEigenvalue (a b d : ℝ) : ℝ :=
  meanEnergy a d + eigenSqrt a b d

/-- The lower eigenvalue
$$\lambda_-=\frac{a+d}{2}-\sqrt{\left(\frac{a-d}{2}\right)^2+b^2}.$$ -/
noncomputable def lowerEigenvalue (a b d : ℝ) : ℝ :=
  meanEnergy a d - eigenSqrt a b d

/-- The energy gap $\lambda_+-\lambda_-$ between the upper and the lower
electronic surface. -/
noncomputable def gap (a b d : ℝ) : ℝ :=
  upperEigenvalue a b d - lowerEigenvalue a b d

/-- The gap written in the two splitting coordinates
$x=(a-d)/2$ (half the diagonal splitting) and $y=b$ (the coupling):
$$2\sqrt{x^2+y^2}.$$
This is the Euclidean norm of the two-vector $(x,y)$ scaled by two; it makes
the conical (degree-one homogeneous) structure of the declared model explicit. -/
noncomputable def splittingGap (x y : ℝ) : ℝ :=
  2 * Real.sqrt (x ^ 2 + y ^ 2)

/-- The characteristic determinant $\det(\lambda I-H)$ of the two-state
Hamiltonian. -/
noncomputable def charDet (a b d lam : ℝ) : ℝ :=
  Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - hamiltonian a b d)

/-- `lam` is an eigenvalue of $H$: there exists a nonzero real eigenvector
$v$ with $Hv=\lambda v$.  Over `ℝ`, and for a real symmetric matrix, this is
equivalent to $\det(\lambda I-H)=0$ (`CI.isEigenvalue_iff_charDet`). -/
def IsEigenvalue (a b d lam : ℝ) : Prop :=
  ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ hamiltonian a b d *ᵥ v = lam • v

/-! ### Nuclear-coordinate dependence -/

/-- A real symmetric two-state Hamiltonian depending on nuclear coordinates:
`a`, `b`, `d` are real functions on an arbitrary nuclear-coordinate type `X`.
No topology, differentiability or metric on `X` is assumed; all statements are
pointwise in the nuclear coordinate `x`. -/
structure TwoStateSurface (X : Type*) where
  /-- Diagonal energy of the first state, as a function of the nuclear
  coordinate. -/
  a : X → ℝ
  /-- Real coupling between the two states, as a function of the nuclear
  coordinate. -/
  b : X → ℝ
  /-- Diagonal energy of the second state, as a function of the nuclear
  coordinate. -/
  d : X → ℝ

namespace TwoStateSurface

variable {X : Type*}

/-- The Hamiltonian matrix at the nuclear geometry `x`. -/
def hamiltonianAt (S : TwoStateSurface X) (x : X) : Matrix (Fin 2) (Fin 2) ℝ :=
  hamiltonian (S.a x) (S.b x) (S.d x)

/-- The upper eigenvalue at `x`. -/
noncomputable def upperAt (S : TwoStateSurface X) (x : X) : ℝ :=
  upperEigenvalue (S.a x) (S.b x) (S.d x)

/-- The lower eigenvalue at `x`. -/
noncomputable def lowerAt (S : TwoStateSurface X) (x : X) : ℝ :=
  lowerEigenvalue (S.a x) (S.b x) (S.d x)

/-- The energy gap at the nuclear geometry `x`. -/
noncomputable def gapAt (S : TwoStateSurface X) (x : X) : ℝ :=
  gap (S.a x) (S.b x) (S.d x)

/-- The surface is degenerate at `x`: the diagonal energies coincide and the
coupling vanishes. -/
def DegenerateAt (S : TwoStateSurface X) (x : X) : Prop :=
  S.a x = S.d x ∧ S.b x = 0

/-- The set of nuclear geometries at which the two surfaces are degenerate,
i.e. the zero set of the gap function. -/
noncomputable def degeneracySet (S : TwoStateSurface X) : Set X :=
  {x | S.gapAt x = 0}

/-- The set of nuclear geometries at which the diagonal energies cross,
i.e. $a(x)=d(x)$; at such a point the surfaces still repel unless $b(x)=0$. -/
def crossingSet (S : TwoStateSurface X) : Set X :=
  {x | S.a x = S.d x}

end TwoStateSurface

/-! ### The shared kernel spectral interface -/

/-- The two-level energy ladder of the declared model: level `0` is the lower
eigenvalue $\lambda_-$ and every level `n+1` is the upper eigenvalue
$\lambda_+$.  This instantiates the shared kernel structure
`ChemLean.Kernel.SpectralModel`, whose only requirement is a distinguished
ground level below all others. -/
noncomputable def twoLevelEnergy (a b d : ℝ) : ℕ → ℝ
  | 0 => lowerEigenvalue a b d
  | _ + 1 => upperEigenvalue a b d

/-- The declared two-state spectrum packaged in the shared kernel structure
`ChemLean.Kernel.SpectralModel`.  The ground level is $\lambda_-$ and all
excited levels are $\lambda_+$; the model therefore has a two-point spectrum. -/
noncomputable def spectralModel (a b d : ℝ) : SpectralModel where
  energy := twoLevelEnergy a b d
  ground_le := by
    intro n
    cases n with
    | zero => simp [twoLevelEnergy]
    | succ k =>
        simp only [twoLevelEnergy]
        unfold lowerEigenvalue upperEigenvalue meanEnergy
        have hs : 0 ≤ eigenSqrt a b d := Real.sqrt_nonneg _
        linarith

end CI
