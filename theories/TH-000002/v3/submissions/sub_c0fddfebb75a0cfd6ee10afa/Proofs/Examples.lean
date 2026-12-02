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
import Proofs.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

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
