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
import Definitions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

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
