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
import Proofs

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
