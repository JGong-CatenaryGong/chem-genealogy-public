/- Interface copy: TH-000002 v3, submission sub_c0fddfebb75a0cfd6ee10afa. Declaration names and signatures are unchanged. -/
import ChemLean.Kernel.Spectral
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Set.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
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

/-
  Theory TH-000002 — Conical Intersection (锥形交叉)
  Proofs/Basic module: the algebraic core of the declared two-state model.

  Contents / 内容:
  * `charDet_eq` — the characteristic determinant of
    $H=\begin{pmatrix}a&b\\b&d\end{pmatrix}$ is $(λ-a)(λ-d)-b^2$;
  * `charDet_factors` — it factors as $(λ-λ_+)(λ-λ_-)$ with the closed forms
    $λ_\pm=(a+d)/2\pm\sqrt{((a-d)/2)^2+b^2}$;
  * `isEigenvalue_iff_charDet`, `isEigenvalue_iff` — the eigenvalues of the
    matrix (nonzero real eigenvectors) are exactly $λ_+$ and $λ_-$;
  * `upper_isEigenvalue`, `lower_isEigenvalue` — both closed forms are realised
    by actual eigenvectors;
  * `lower_le_upper`, `eigenvalues_sum`, `eigenvalues_product` — ordering and
    Vieta identities;
  * `gap_eq_two_sqrt`, `gap_eq_sqrt`, `gap_sq`, `gap_nonneg`,
    `gap_eq_zero_iff`, `gap_pos_iff` — the energy gap and its degeneracy
    condition;
  * `gap_swap`, `gap_add_const` — invariance of the gap under exchange of the
    two states and under a common shift of the energy zero;
  * `gap_eq_splittingGap`, `splittingGap_smul` — the gap as the Euclidean norm
    of the splitting vector $(x,y)=((a-d)/2,b)$, hence degree-one homogeneous
    along rays (the conical structure of the declared model);
  * `TwoStateSurface.*` — the same results pointwise on nuclear coordinates,
    including the degeneracy-set identity;
  * `spectralModel_*` — the two-level spectrum as the shared kernel
    `SpectralModel`, with its ground-level degeneracy characterized.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/







namespace CI

open ChemLean.Kernel Matrix

/-! ### The characteristic determinant -/

/-- The characteristic determinant of the real symmetric two-state
Hamiltonian is the polynomial
$$\det(\lambda I-H)=(\lambda-a)(\lambda-d)-b^2.$$ -/
theorem charDet_eq (a b d lam : ℝ) :
    charDet a b d lam = (lam - a) * (lam - d) - b ^ 2 := by
  unfold charDet hamiltonian
  rw [Matrix.det_fin_two]
  simp
  ring

/-- The characteristic determinant factors through the two closed-form
eigenvalues:
$$\det(\lambda I-H)=(\lambda-\lambda_+)(\lambda-\lambda_-),
\qquad \lambda_\pm=\frac{a+d}{2}\pm\sqrt{\left(\frac{a-d}{2}\right)^2+b^2}.$$ -/
theorem charDet_factors (a b d lam : ℝ) :
    charDet a b d lam =
      (lam - upperEigenvalue a b d) * (lam - lowerEigenvalue a b d) := by
  rw [charDet_eq]
  unfold upperEigenvalue lowerEigenvalue meanEnergy eigenSqrt
  have hs : (Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)) ^ 2 =
      ((a - d) / 2) ^ 2 + b ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [hs]

/-- `λ_+` is a root of the characteristic polynomial. -/
theorem charDet_upper (a b d : ℝ) :
    charDet a b d (upperEigenvalue a b d) = 0 := by
  rw [charDet_factors]
  simp

/-- `λ_-` is a root of the characteristic polynomial. -/
theorem charDet_lower (a b d : ℝ) :
    charDet a b d (lowerEigenvalue a b d) = 0 := by
  rw [charDet_factors]
  simp

/-! ### Eigenvalues of the matrix -/

/-- For a real matrix, `det(λI-H)=0` is equivalent to the existence of a
nonzero real eigenvector with eigenvalue `λ`.  The forward direction uses the
dimension-two singular-matrix criterion `Matrix.exists_mulVec_eq_zero_iff`. -/
theorem isEigenvalue_iff_charDet (a b d lam : ℝ) :
    IsEigenvalue a b d lam ↔ charDet a b d lam = 0 := by
  constructor
  · rintro ⟨v, hv, hve⟩
    have hzero : (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - hamiltonian a b d) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hve, sub_self]
    have hdet := (Matrix.exists_mulVec_eq_zero_iff
      (M := lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - hamiltonian a b d)).mp
        ⟨v, hv, hzero⟩
    simpa [charDet] using hdet
  · intro hdet
    obtain ⟨v, hv, hzero⟩ := (Matrix.exists_mulVec_eq_zero_iff
      (M := lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - hamiltonian a b d)).mpr
        (by simpa [charDet] using hdet)
    refine ⟨v, hv, ?_⟩
    have h := hzero
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    exact (sub_eq_zero.mp h).symm

/-- **Complete spectrum.**  A real number `λ` is an eigenvalue of the declared
two-state Hamiltonian if and only if it is one of the two closed forms
$(a+d)/2\pm\sqrt{((a-d)/2)^2+b^2}$.  No eigenvalue is missing and no fourth
one exists. -/
theorem isEigenvalue_iff (a b d lam : ℝ) :
    IsEigenvalue a b d lam ↔
      lam = upperEigenvalue a b d ∨ lam = lowerEigenvalue a b d := by
  rw [isEigenvalue_iff_charDet, charDet_factors, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  · rintro (h | h)
    · exact Or.inl (by rw [h]; ring)
    · exact Or.inr (by rw [h]; ring)

/-- The upper closed form is an eigenvalue of the matrix, realised by a
nonzero real eigenvector. -/
theorem upper_isEigenvalue (a b d : ℝ) :
    IsEigenvalue a b d (upperEigenvalue a b d) :=
  (isEigenvalue_iff a b d (upperEigenvalue a b d)).mpr (Or.inl rfl)

/-- The lower closed form is an eigenvalue of the matrix, realised by a
nonzero real eigenvector. -/
theorem lower_isEigenvalue (a b d : ℝ) :
    IsEigenvalue a b d (lowerEigenvalue a b d) :=
  (isEigenvalue_iff a b d (lowerEigenvalue a b d)).mpr (Or.inr rfl)

/-- The lower eigenvalue does not exceed the upper one. -/
theorem lower_le_upper (a b d : ℝ) :
    lowerEigenvalue a b d ≤ upperEigenvalue a b d := by
  unfold lowerEigenvalue upperEigenvalue meanEnergy
  have hs : 0 ≤ eigenSqrt a b d := Real.sqrt_nonneg _
  linarith

/-! ### Vieta identities -/

/-- The eigenvalues sum to the trace: $\lambda_++\lambda_-=a+d$. -/
theorem eigenvalues_sum (a b d : ℝ) :
    upperEigenvalue a b d + lowerEigenvalue a b d = a + d := by
  unfold upperEigenvalue lowerEigenvalue meanEnergy
  ring

/-- The eigenvalues multiply to the determinant:
$\lambda_+\lambda_-=ad-b^2$. -/
theorem eigenvalues_product (a b d : ℝ) :
    upperEigenvalue a b d * lowerEigenvalue a b d = a * d - b ^ 2 := by
  unfold upperEigenvalue lowerEigenvalue meanEnergy eigenSqrt
  have hs : (Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)) ^ 2 =
      ((a - d) / 2) ^ 2 + b ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [hs]

/-! ### The energy gap -/

/-- The gap is twice the square-root term:
$$\lambda_+-\lambda_-=2\sqrt{\left(\frac{a-d}{2}\right)^2+b^2}.$$ -/
theorem gap_eq_two_sqrt (a b d : ℝ) :
    gap a b d = 2 * eigenSqrt a b d := by
  unfold gap upperEigenvalue lowerEigenvalue meanEnergy
  ring

/-- **Gap formula of the card.**  The energy gap equals
$$\sqrt{(a-d)^2+4b^2}.$$ -/
theorem gap_eq_sqrt (a b d : ℝ) :
    gap a b d = Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) := by
  rw [gap_eq_two_sqrt]
  unfold eigenSqrt
  have hs : (2 * Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2)) ^ 2 =
      (a - d) ^ 2 + 4 * b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [← hs, Real.sqrt_sq (by positivity)]

/-- Squared form of the gap formula. -/
theorem gap_sq (a b d : ℝ) :
    gap a b d ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := by
  rw [gap_eq_sqrt]
  exact Real.sq_sqrt (by positivity)

/-- The gap is nonnegative. -/
theorem gap_nonneg (a b d : ℝ) : 0 ≤ gap a b d := by
  rw [gap_eq_sqrt]
  exact Real.sqrt_nonneg _

/-- **Degeneracy condition (primary claim of the card).**  The energy gap
vanishes if and only if the diagonal energies coincide and the coupling
vanishes: `gap a b d = 0 ↔ a = d ∧ b = 0`. -/
theorem gap_eq_zero_iff (a b d : ℝ) :
    gap a b d = 0 ↔ a = d ∧ b = 0 := by
  rw [gap_eq_sqrt]
  constructor
  · intro h
    have hsq : (a - d) ^ 2 + 4 * b ^ 2 = 0 := by
      have hs := Real.sq_sqrt
        (show 0 ≤ (a - d) ^ 2 + 4 * b ^ 2 by positivity)
      nlinarith [hs, h]
    constructor
    · nlinarith [sq_nonneg (a - d), sq_nonneg b]
    · nlinarith [sq_nonneg (a - d), sq_nonneg b]
  · rintro ⟨rfl, rfl⟩
    simp

/-- Strict positivity of the gap is exactly non-degeneracy. -/
theorem gap_pos_iff (a b d : ℝ) :
    0 < gap a b d ↔ ¬ (a = d ∧ b = 0) := by
  constructor
  · intro hpos hdeg
    have hzero : gap a b d = 0 := (gap_eq_zero_iff a b d).mpr hdeg
    linarith
  · intro h
    have hne : gap a b d ≠ 0 := by
      intro hzero
      exact h ((gap_eq_zero_iff a b d).mp hzero)
    exact lt_of_le_of_ne (gap_nonneg a b d) (Ne.symm hne)

/-- The gap is invariant under exchanging the two states. -/
theorem gap_swap (a b d : ℝ) : gap d b a = gap a b d := by
  rw [gap_eq_sqrt, gap_eq_sqrt]
  congr 1
  ring

/-- The gap is invariant under a common shift of the energy zero:
only the diagonal splitting $a-d$ enters. -/
theorem gap_add_const (a b d c : ℝ) :
    gap (a + c) b (d + c) = gap a b d := by
  rw [gap_eq_sqrt, gap_eq_sqrt]
  congr 1
  ring

/-! ### Splitting coordinates and the conical structure -/

/-- The gap in the splitting coordinates $x=(a-d)/2$, $y=b$:
$$2\sqrt{x^2+y^2}.$$ -/
theorem gap_eq_splittingGap (a b d : ℝ) :
    gap a b d = splittingGap ((a - d) / 2) b := by
  rw [gap_eq_two_sqrt]
  simp [splittingGap, eigenSqrt]

/-- **Conical homogeneity.**  Along every ray in the two-dimensional
splitting/coupling plane, the gap is linear in the distance from the
degeneracy point: for `t ≥ 0`,
$$2\sqrt{(tx)^2+(ty)^2}=t\cdot 2\sqrt{x^2+y^2}.$$
This is the algebraic content of the "conical" shape of the declared model; it
is a property of the two-state model only and is not a classification of
molecular intersections. -/
theorem splittingGap_smul (t x y : ℝ) (ht : 0 ≤ t) :
    splittingGap (t * x) (t * y) = t * splittingGap x y := by
  unfold splittingGap
  rw [show (t * x) ^ 2 + (t * y) ^ 2 = t ^ 2 * (x ^ 2 + y ^ 2) by ring]
  rw [Real.sqrt_mul (by positivity)]
  rw [Real.sqrt_sq ht]
  ring

/-- The splitting gap is nonnegative. -/
theorem splittingGap_nonneg (x y : ℝ) : 0 ≤ splittingGap x y := by
  unfold splittingGap
  positivity

/-! ### Nuclear-coordinate dependence -/

namespace TwoStateSurface

variable {X : Type*}

/-- **Pointwise degeneracy condition on nuclear coordinates.**  At a nuclear
geometry `x`, the gap vanishes if and only if `a x = d x` and `b x = 0`. -/
theorem gapAt_eq_zero_iff (S : TwoStateSurface X) (x : X) :
    S.gapAt x = 0 ↔ S.DegenerateAt x :=
  gap_eq_zero_iff (S.a x) (S.b x) (S.d x)

/-- The gap is nonnegative at every nuclear geometry. -/
theorem gapAt_nonneg (S : TwoStateSurface X) (x : X) : 0 ≤ S.gapAt x :=
  gap_nonneg (S.a x) (S.b x) (S.d x)

/-- The gap is strictly positive away from the degenerate geometries. -/
theorem gapAt_pos_iff (S : TwoStateSurface X) (x : X) :
    0 < S.gapAt x ↔ ¬ S.DegenerateAt x :=
  gap_pos_iff (S.a x) (S.b x) (S.d x)

/-- **Degeneracy set of the surfaces.**  The set of nuclear geometries where
the two potential-energy surfaces are degenerate is exactly the common zero
set of the diagonal splitting and the coupling:
$$\{x \mid \mathrm{gap}(x)=0\}=\{x \mid a(x)=d(x)\ \wedge\ b(x)=0\}.$$ -/
theorem degeneracySet_eq (S : TwoStateSurface X) :
    S.degeneracySet = {x | S.a x = S.d x ∧ S.b x = 0} := by
  ext x
  exact gapAt_eq_zero_iff S x

/-- At a crossing $a(x)=d(x)$ the degeneracy condition reduces to the
vanishing of the coupling: `gap(x)=0 ↔ b(x)=0`. -/
theorem gapAt_eq_zero_iff_of_crossing (S : TwoStateSurface X) (x : X)
    (hcross : S.a x = S.d x) : S.gapAt x = 0 ↔ S.b x = 0 := by
  rw [gapAt_eq_zero_iff]
  constructor
  · exact fun h => h.2
  · intro hb
    exact ⟨hcross, hb⟩

/-- At a crossing $a(x)=d(x)$ with nonzero coupling the surfaces repel: the
gap is strictly positive.  Thus not every crossing is a degeneracy, in line
with the card's non-claim that every crossing is conical. -/
theorem gapAt_pos_of_crossing_of_coupling_ne_zero (S : TwoStateSurface X) (x : X)
    (hcross : S.a x = S.d x) (hb : S.b x ≠ 0) : 0 < S.gapAt x := by
  have hzero := gapAt_eq_zero_iff_of_crossing S x hcross
  have hne : S.gapAt x ≠ 0 := fun h0 => hb (hzero.mp h0)
  exact lt_of_le_of_ne (gapAt_nonneg S x) (Ne.symm hne)

/-- Every point of the crossing set $\{x \mid a(x)=d(x)\}$ with nonzero
coupling has strictly positive gap. -/
theorem gapAt_pos_of_mem_crossingSet (S : TwoStateSurface X) {x : X}
    (hx : x ∈ S.crossingSet) (hb : S.b x ≠ 0) : 0 < S.gapAt x :=
  S.gapAt_pos_of_crossing_of_coupling_ne_zero x hx hb

end TwoStateSurface

/-! ### The shared kernel spectral interface -/

/-- The ground level of `spectralModel` is the lower eigenvalue. -/
theorem spectralModel_energy_zero (a b d : ℝ) :
    (spectralModel a b d).energy 0 = lowerEigenvalue a b d := rfl

/-- The first excited level of `spectralModel` is the upper eigenvalue. -/
theorem spectralModel_energy_one (a b d : ℝ) :
    (spectralModel a b d).energy 1 = upperEigenvalue a b d := rfl

/-- The `SpectralModel` gap between levels `1` and `0` is the energy gap
`CI.gap`. -/
theorem spectralModel_gap (a b d : ℝ) :
    (spectralModel a b d).energy 1 - (spectralModel a b d).energy 0 = gap a b d := by
  rw [spectralModel_energy_zero, spectralModel_energy_one]
  rfl

/-- **Kernel-interface degeneracy.**  In the shared kernel structure
`SpectralModel`, the first excited level is degenerate with the ground level
if and only if `a = d` and `b = 0`. -/
theorem spectralModel_isGroundLevel_one_iff (a b d : ℝ) :
    (spectralModel a b d).isGroundLevel 1 ↔ a = d ∧ b = 0 := by
  unfold SpectralModel.isGroundLevel
  rw [spectralModel_energy_zero, spectralModel_energy_one]
  show upperEigenvalue a b d = lowerEigenvalue a b d ↔ a = d ∧ b = 0
  rw [show upperEigenvalue a b d = lowerEigenvalue a b d ↔
    upperEigenvalue a b d - lowerEigenvalue a b d = 0 from sub_eq_zero.symm]
  exact gap_eq_zero_iff a b d

end CI

/-
  Theory TH-000002 — Conical Intersection (锥形交叉)
  Proofs/Examples module: concrete numerical witnesses.

  These are non-triviality checks for the card-level results, not new theory:
  * `degenerateWitness` — the fully degenerate case $a=d=b=0$ has gap `0`
    (`gap 0 0 0 = 0`);
  * `pythagoreanWitness` — $H=\begin{pmatrix}3&2\\2&0\end{pmatrix}$ has
    eigenvalues `4` and `-1` and gap `5`, with explicit eigenvectors;
  * `avoidedCrossingWitness` — $a=d=0$, $b=1$: a crossing of the diagonals with
    nonzero coupling has gap `2` and is **not** degenerate;
  * `zeroCouplingWitness` — $a=1$, $d=-1$, $b=0$: zero coupling alone does not
    degenerate the surfaces; the gap is `2`;
  * `energyShiftWitness` — a common shift of the diagonal preserves the gap;
  * `surfaceWitness` — a concrete nuclear-coordinate family
    $a(x)=x,\ b(x)=x,\ d(x)=0$ with degeneracy exactly at $x=0$.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/





namespace CI

open ChemLean.Kernel Matrix

/-! ### Degenerate witness -/

/-- At $a=d=b=0$ the gap vanishes. -/
theorem degenerateWitness_gap : gap 0 0 0 = 0 := by
  rw [gap_eq_zero_iff]
  exact ⟨rfl, rfl⟩

/-- At $a=d=b=0$ both closed-form eigenvalues are zero. -/
theorem degenerateWitness_eigenvalues :
    upperEigenvalue 0 0 0 = 0 ∧ lowerEigenvalue 0 0 0 = 0 := by
  constructor <;>
    simp [upperEigenvalue, lowerEigenvalue, meanEnergy, eigenSqrt]

/-- At $a=d=b=0$ both closed forms are realised as eigenvalues by the two
standard basis vectors. -/
theorem degenerateWitness_spectrum : IsEigenvalue 0 0 0 0 := by
  have h := upper_isEigenvalue 0 0 0
  rwa [degenerateWitness_eigenvalues.1] at h

/-! ### A Pythagorean witness with explicit eigenvectors -/

/-- Explicit eigenvector of $H=\begin{pmatrix}3&2\\2&0\end{pmatrix}$ for the
upper eigenvalue `4`: $v=(2,1)^T$. -/
theorem pythagoreanWitness_upper_eigenvector :
    hamiltonian 3 2 0 *ᵥ ![(2 : ℝ), 1] = (4 : ℝ) • ![(2 : ℝ), 1] := by
  funext i
  fin_cases i
  · simp [hamiltonian]
    norm_num
  · simp [hamiltonian]
    norm_num

/-- Explicit eigenvector of $H=\begin{pmatrix}3&2\\2&0\end{pmatrix}$ for the
lower eigenvalue `-1`: $v=(1,-2)^T$. -/
theorem pythagoreanWitness_lower_eigenvector :
    hamiltonian 3 2 0 *ᵥ ![(1 : ℝ), -2] = (-1 : ℝ) • ![(1 : ℝ), -2] := by
  funext i
  fin_cases i
  · simp [hamiltonian]
    norm_num
  · simp [hamiltonian]

/-- The upper closed form of $H=\begin{pmatrix}3&2\\2&0\end{pmatrix}$ is `4`. -/
theorem pythagoreanWitness_upper : upperEigenvalue 3 2 0 = 4 := by
  simp only [upperEigenvalue, meanEnergy, eigenSqrt]
  have hsq : (((3 : ℝ) - 0) / 2) ^ 2 + 2 ^ 2 = (5 / 2) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The lower closed form of $H=\begin{pmatrix}3&2\\2&0\end{pmatrix}$ is `-1`. -/
theorem pythagoreanWitness_lower : lowerEigenvalue 3 2 0 = -1 := by
  simp only [lowerEigenvalue, meanEnergy, eigenSqrt]
  have hsq : (((3 : ℝ) - 0) / 2) ^ 2 + 2 ^ 2 = (5 / 2) ^ 2 := by norm_num
  rw [hsq, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The gap of $H=\begin{pmatrix}3&2\\2&0\end{pmatrix}$ is `5`. -/
theorem pythagoreanWitness_gap : gap 3 2 0 = 5 := by
  rw [gap_eq_sqrt]
  norm_num
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### The two conjuncts are both necessary -/

/-- A crossing of the diagonals ($a=d=0$) with nonzero coupling ($b=1$) is not
degenerate: the gap is `2`. -/
theorem avoidedCrossingWitness_gap : gap 0 1 0 = 2 := by
  rw [gap_eq_sqrt]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The avoided-crossing witness has positive gap and is not degenerate. -/
theorem avoidedCrossingWitness_not_degenerate : ¬ (0 = (0 : ℝ) ∧ (1 : ℝ) = 0) := by
  norm_num

/-- Zero coupling alone ($a=1$, $d=-1$, $b=0$) is not a degeneracy: the
diagonal splitting leaves the gap `2`. -/
theorem zeroCouplingWitness_gap : gap 1 0 (-1) = 2 := by
  rw [gap_eq_sqrt]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The zero-coupling witness has positive gap and is not degenerate. -/
theorem zeroCouplingWitness_not_degenerate : ¬ ((1 : ℝ) = -1 ∧ (0 : ℝ) = 0) := by
  norm_num

/-! ### Energy-zero invariance -/

/-- Shifting both diagonal entries by `7` leaves the gap of the Pythagorean
witness unchanged. -/
theorem energyShiftWitness_gap : gap (3 + 7) 2 (0 + 7) = 5 := by
  rw [gap_add_const]
  exact pythagoreanWitness_gap

/-! ### A nuclear-coordinate family -/

/-- The nuclear-coordinate family $a(x)=x$, $b(x)=x$, $d(x)=0$ on $X=\mathbb R$.
It is degenerate only at $x=0$, where $a(0)=d(0)=b(0)=0$. -/
def surfaceWitness : TwoStateSurface ℝ where
  a := fun x => x
  b := fun x => x
  d := fun _ => 0

/-- The surface witness is degenerate at the nuclear geometry `0`. -/
theorem surfaceWitness_degenerate_zero : surfaceWitness.gapAt 0 = 0 :=
  (TwoStateSurface.gapAt_eq_zero_iff surfaceWitness 0).mpr ⟨rfl, rfl⟩

/-- At the nuclear geometry `1` the surface witness is not degenerate; its gap
is $\sqrt5$. -/
theorem surfaceWitness_gap_one : surfaceWitness.gapAt 1 = Real.sqrt 5 := by
  simp [TwoStateSurface.gapAt, gap_eq_sqrt, surfaceWitness]
  norm_num

/-- The surface witness has strictly positive gap at `x = 1`. -/
theorem surfaceWitness_gap_one_pos : 0 < surfaceWitness.gapAt 1 := by
  rw [TwoStateSurface.gapAt_pos_iff]
  simp [TwoStateSurface.DegenerateAt, surfaceWitness]

/-! ### Kernel-interface witnesses -/

/-- The fully degenerate two-level spectrum has its first excited level
degenerate with the ground level. -/
theorem spectralModelWitness_degenerate :
    (spectralModel 0 0 0).isGroundLevel 1 :=
  (spectralModel_isGroundLevel_one_iff 0 0 0).mpr ⟨rfl, rfl⟩

/-- The Pythagorean two-level spectrum is not ground-degenerate at level `1`:
the gap is `5`. -/
theorem spectralModelWitness_not_degenerate :
    ¬ (spectralModel 3 2 0).isGroundLevel 1 := by
  rw [spectralModel_isGroundLevel_one_iff]
  norm_num

end CI

/-
  Theory TH-000002 — Conical Intersection (锥形交叉)
  Statements module: the reported results of the Theory Card, in the card's own
  notation.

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

  Mapping to Lean / 与 Lean 的对应:
  * "its eigenvalues are ..." → `eigenvalues_closed_form` (the two closed forms
    are exactly the real eigenvalues of the matrix, characterized through
    nonzero real eigenvectors) together with `upper_isEigenvalue` and
    `lower_isEigenvalue` (existence of eigenvectors);
  * "hence the energy gap is sqrt((a-d)^2+4b^2)" → `gap_formula`;
  * "the gap vanishes if and only if a=d and b=0" → `degeneracy_criterion`,
    packaged with the gap formula as the primary result
    `conical_intersection_criterion`;
  * "depending on nuclear coordinates" → `degeneracy_set`, the same criterion
    pointwise on an arbitrary nuclear-coordinate type, and
    `degeneracy_set_of_crossing` / `crossing_gap_pos`;
  * the kernel-shared spectral interface → `spectral_ground_degeneracy`.

  Nothing beyond the declared real symmetric two-state model is asserted: the
  card's scope caveat is recorded in `report.json` (`limitations`) and no
  molecular electronic-structure model, nonadiabatic dynamics, or general
  classification of intersections is introduced.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace CI

open ChemLean.Kernel Matrix

/-! ### Eigenvalues -/

/-- **Card statement, eigenvalues.**  A real number `λ` is an eigenvalue of
$H=\begin{pmatrix}a&b\\b&d\end{pmatrix}$ (i.e. has a nonzero real eigenvector)
if and only if it is
$$\frac{a+d}{2}\pm\sqrt{\left(\frac{a-d}{2}\right)^2+b^2}.$$ -/
theorem eigenvalues_closed_form (a b d lam : ℝ) :
    IsEigenvalue a b d lam ↔
      lam = (a + d) / 2 + Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2) ∨
      lam = (a + d) / 2 - Real.sqrt (((a - d) / 2) ^ 2 + b ^ 2) := by
  simpa [upperEigenvalue, lowerEigenvalue, meanEnergy, eigenSqrt] using
    isEigenvalue_iff a b d lam

/-- The upper closed form is an eigenvalue of the matrix (with an explicit
nonzero eigenvector, not merely a formal root of a polynomial). -/
theorem upper_eigenvalue_realized (a b d : ℝ) :
    IsEigenvalue a b d (upperEigenvalue a b d) :=
  upper_isEigenvalue a b d

/-- The lower closed form is an eigenvalue of the matrix. -/
theorem lower_eigenvalue_realized (a b d : ℝ) :
    IsEigenvalue a b d (lowerEigenvalue a b d) :=
  lower_isEigenvalue a b d

/-! ### The energy gap -/

/-- **Card statement, gap formula.**
$$\lambda_+-\lambda_-=\sqrt{(a-d)^2+4b^2}.$$ -/
theorem gap_formula (a b d : ℝ) :
    gap a b d = Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) :=
  gap_eq_sqrt a b d

/-- **Card statement, degeneracy criterion.**  The gap vanishes exactly when
the diagonal energies coincide and the coupling vanishes:
$$\sqrt{(a-d)^2+4b^2}=0 \iff a=d\ \wedge\ b=0.$$ -/
theorem degeneracy_criterion (a b d : ℝ) :
    gap a b d = 0 ↔ a = d ∧ b = 0 :=
  gap_eq_zero_iff a b d

/-- **Primary result.**  The declared real symmetric two-state model has gap
$\sqrt{(a-d)^2+4b^2}$, and this gap vanishes if and only if `a = d` and
`b = 0`.  This is exactly the card's combination of the gap formula with the
degeneracy criterion, and it is the statement used by the relation interface. -/
theorem conical_intersection_criterion (a b d : ℝ) :
    gap a b d = Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) ∧
      (gap a b d = 0 ↔ a = d ∧ b = 0) :=
  ⟨gap_formula a b d, degeneracy_criterion a b d⟩

/-- Away from degeneracy the gap is strictly positive. -/
theorem gap_pos_of_nondegenerate (a b d : ℝ)
    (h : ¬ (a = d ∧ b = 0)) : 0 < gap a b d :=
  (gap_pos_iff a b d).mpr h

/-- At a degeneracy the gap vanishes. -/
theorem gap_zero_of_degenerate (a b d : ℝ)
    (h : a = d ∧ b = 0) : gap a b d = 0 :=
  (degeneracy_criterion a b d).mpr h

/-! ### Nuclear-coordinate form -/

/-- **Card statement, nuclear coordinates.**  For a real symmetric two-state
Hamiltonian whose entries are functions of a nuclear coordinate `x`, the set of
degenerate geometries is exactly the set where `a x = d x` and `b x = 0`. -/
theorem degeneracy_set {X : Type*} (S : TwoStateSurface X) :
    S.degeneracySet = {x | S.a x = S.d x ∧ S.b x = 0} :=
  S.degeneracySet_eq

/-- At a crossing `a(x) = d(x)`, degeneracy is equivalent to vanishing of the
coupling `b(x)`. -/
theorem degeneracy_set_of_crossing {X : Type*} (S : TwoStateSurface X) (x : X)
    (hcross : S.a x = S.d x) :
    S.gapAt x = 0 ↔ S.b x = 0 :=
  S.gapAt_eq_zero_iff_of_crossing x hcross

/-- A crossing with nonzero coupling is an avoided crossing: the gap is
strictly positive. -/
theorem crossing_gap_pos {X : Type*} (S : TwoStateSurface X) (x : X)
    (hcross : S.a x = S.d x) (hb : S.b x ≠ 0) : 0 < S.gapAt x :=
  S.gapAt_pos_of_crossing_of_coupling_ne_zero x hcross hb

/-! ### Shared kernel interface -/

/-- **Kernel-interface form.**  The two-level spectrum packaged in
`ChemLean.Kernel.SpectralModel` is degenerate at the first excited level
exactly when `a = d` and `b = 0`. -/
theorem spectral_ground_degeneracy (a b d : ℝ) :
    (spectralModel a b d).isGroundLevel 1 ↔ a = d ∧ b = 0 :=
  spectralModel_isGroundLevel_one_iff a b d

end CI
