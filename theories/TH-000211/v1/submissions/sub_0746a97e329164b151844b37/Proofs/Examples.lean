/-
  ChemLean — Landé spin–orbit interval rule (TH-000211), concrete checks.

  朗德自旋–轨道能级间隔规则：具体非平凡性检查。

  The checks are deliberately concrete and independent of the general proofs:

  * carbon $^3P$ ($L=1$, $S=1$, allowed $J=0,1,2$): with $A=1$ J and $E_0=0$ the levels
    are $-2,-1,1$ J, so the splittings are $1$ J and $2$ J, i.e. $A\,J$ with
    $J=1,2$; their ratio is $2=J_2/J_1$;
  * a half-integer term $L=2$, $S=1/2$ with $A=-3/2$ J: the allowed $J$ values are
    $3/2,5/2,\dots$ and the first splitting is $-15/4$ J $=A\cdot 5/2$;
  * negative coupling $A=-1$ J reverses the order of the carbon levels;
  * vanishing coupling $A=0$ makes all levels degenerate;
  * an added $C J^2$ term (standing in for corrections beyond first order) destroys the
    proportionality of adjacent splittings, so the interval law is not a formal tautology;
  * the operator identity is instantiated on non-diagonal, non-commuting $2\times2$
    rational matrices that commute with one another, and a second matrix pair shows that
    dropping the commutation hypothesis makes the identity fail.

  Theory Card: TH-000211 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
import Proofs.Operator
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

namespace ChemLean.Lande.Examples

open ChemLean.Kernel

noncomputable section

/-! ### Carbon $^3P$: $L=1$, $S=1$, $J=0,1,2$ -/

/-- The carbon $^3P$ term with $L=1$ and $S=1$. -/
def carbon3P : TermData := ⟨1, 1, by norm_num, by norm_num⟩

/-- The three allowed levels of $^3P$ with $A=1$ J and $E_0=0$: $-2,-1,1$ J. -/
theorem carbon3P_levels :
    (carbon3P.levelEnergy 1 0 0).val = -2 ∧
      (carbon3P.levelEnergy 1 0 1).val = -1 ∧
        (carbon3P.levelEnergy 1 0 2).val = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy,
      TermData.J, TermData.Jmin, carbon3P]

/-- The adjacent splittings of $^3P$ are $1$ J and $2$ J, proportional to $J=1,2$. -/
theorem carbon3P_interval :
    (carbon3P.levelEnergy 1 0 1 - carbon3P.levelEnergy 1 0 0).val = 1 ∧
      (carbon3P.levelEnergy 1 0 2 - carbon3P.levelEnergy 1 0 1).val = 2 := by
  constructor <;>
    norm_num [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy,
      TermData.J, TermData.Jmin, carbon3P, Energy.sub_val]

/-- The ratio of the two carbon splittings is $2=J_2/J_1$. -/
theorem carbon3P_ratio :
    (carbon3P.levelEnergy 1 0 2 - carbon3P.levelEnergy 1 0 1).val /
        (carbon3P.levelEnergy 1 0 1 - carbon3P.levelEnergy 1 0 0).val =
      carbon3P.J 2 / carbon3P.J 1 := by
  norm_num [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy,
    TermData.J, TermData.Jmin, carbon3P, Energy.sub_val]

/-- The allowed levels of $^3P$ are exactly $n=0,1,2$; level $n=3$ is outside $L+S=2$. -/
theorem carbon3P_allowed :
    carbon3P.AllowedLevel 0 ∧ carbon3P.AllowedLevel 1 ∧ carbon3P.AllowedLevel 2 ∧
      ¬ carbon3P.AllowedLevel 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [TermData.AllowedLevel, TermData.J, TermData.Jmin, TermData.Jmax, carbon3P]

/-- With $A=-1$ J the order of the carbon levels is reversed. -/
theorem carbon3P_negative :
    (carbon3P.levelEnergy (-1) 0 1).val < (carbon3P.levelEnergy (-1) 0 0).val ∧
      (carbon3P.levelEnergy (-1) 0 2).val < (carbon3P.levelEnergy (-1) 0 1).val := by
  constructor <;>
    norm_num [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy,
      TermData.J, TermData.Jmin, carbon3P]

/-! ### A half-integer spin term: $L=2$, $S=1/2$ -/

/-- A term with $L=2$ and $S=1/2$; the allowed $J$ values start at $3/2$. -/
def halfIntegerTerm : TermData := ⟨2, 1/2, by norm_num, by norm_num⟩

/-- The first half-integer splitting with $A=-3/2$ J is $-15/4$ J $=A\cdot(5/2)$. -/
theorem halfInteger_interval :
    halfIntegerTerm.Jmin = 3 / 2 ∧ halfIntegerTerm.J 0 = 3 / 2 ∧
      halfIntegerTerm.J 1 = 5 / 2 ∧
        (halfIntegerTerm.levelEnergy (-3 / 2) 0 1 -
            halfIntegerTerm.levelEnergy (-3 / 2) 0 0).val = -15 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [TermData.Jmin, TermData.J, TermData.levelEnergy, TermData.energyAt,
      TermData.spinOrbitEnergy, halfIntegerTerm, Energy.sub_val]

/-- Zero coupling makes all levels of a term degenerate. -/
theorem zero_coupling_degenerate (T : TermData) (_E0 : ℝ) (n : ℕ) :
    T.levelEnergy 0 _E0 n = T.levelEnergy 0 _E0 0 := by
  ext
  simp [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy]

/-! ### A higher-order correction breaks the proportionality -/

/-- An energy model with an added quadratic term $C J^2$, standing in for corrections
    beyond the first-order spin–orbit model. -/
def quadraticEnergy (T : TermData) (A _E0 C Jj : ℝ) : ℝ :=
  T.spinOrbitEnergy A Jj + C * Jj ^ 2

/-- For carbon $^3P$ with $A=1$ J, $E_0=0$ and $C=1$ J the splittings are $2$ J and
    $5$ J; their ratio $5/2$ differs from $J_2/J_1=2$, so the added quadratic term
    breaks the interval rule. -/
theorem quadratic_breaks_rule :
    let f : ℕ → ℝ := fun n => quadraticEnergy carbon3P 1 0 1 (carbon3P.J n)
    f 1 - f 0 = 2 ∧ f 2 - f 1 = 5 ∧
      (f 2 - f 1) / (f 1 - f 0) ≠ carbon3P.J 2 / carbon3P.J 1 := by
  norm_num [quadraticEnergy, TermData.spinOrbitEnergy, TermData.J, TermData.Jmin,
    carbon3P]

/-! ### Operator identity on concrete matrices -/

/-- A unipotent upper-triangular matrix used to build a commuting family of non-diagonal
    matrices. -/
def matB : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]

/-- `matB ^ 2`. -/
def matB2 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 0, 1]

/-- `matB ^ 3`. -/
def matB3 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 3; 0, 1]

/-- An orbital triple made of powers of `matB`. -/
def Lwitness : OpTriple (Matrix (Fin 2) (Fin 2) ℚ) := ⟨matB, matB2, matB3⟩

/-- A spin triple made of powers of `matB`; all components commute with those of
    `Lwitness`. -/
def Switness : OpTriple (Matrix (Fin 2) (Fin 2) ℚ) := ⟨matB3, matB, matB2⟩

theorem Lwitness_cross_xx : Lwitness.x * Switness.x = Switness.x * Lwitness.x := by
  simp only [Lwitness, Switness, matB, matB3]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem Lwitness_cross_yy : Lwitness.y * Switness.y = Switness.y * Lwitness.y := by
  simp only [Lwitness, Switness, matB, matB2]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem Lwitness_cross_zz : Lwitness.z * Switness.z = Switness.z * Lwitness.z := by
  simp only [Lwitness, Switness, matB2, matB3]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The abstract identity $2\mathbf L\cdot\mathbf S=J^2-L^2-S^2$ holds for the concrete
    non-diagonal commuting matrix triples. -/
theorem matrix_witness :
    2 * OpTriple.dot Lwitness Switness =
      OpTriple.sq (OpTriple.add Lwitness Switness) - OpTriple.sq Lwitness -
        OpTriple.sq Switness :=
  OpTriple.two_dot_eq Lwitness Switness Lwitness_cross_xx Lwitness_cross_yy
    Lwitness_cross_zz

/-- The elementary matrix $E_{01}$. -/
def matA0 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- The elementary matrix $E_{10}$. -/
def matB0 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

/-- A triple with only the `x` component nonzero. -/
def Lbad : OpTriple (Matrix (Fin 2) (Fin 2) ℚ) := ⟨matA0, 0, 0⟩

/-- A triple with only the `x` component nonzero, chosen not to commute with `Lbad`. -/
def Sbad : OpTriple (Matrix (Fin 2) (Fin 2) ℚ) := ⟨matB0, 0, 0⟩

/-- Without the componentwise commutation hypothesis the identity fails: for
    $E_{01}$ and $E_{10}$ the left side is $2E_{00}$ while the right side is the
    identity matrix. -/
theorem cross_comm_needed :
    2 * OpTriple.dot Lbad Sbad ≠
      OpTriple.sq (OpTriple.add Lbad Sbad) - OpTriple.sq Lbad - OpTriple.sq Sbad := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 1) h
  norm_num [OpTriple.dot, OpTriple.sq, OpTriple.add, Lbad, Sbad, matA0, matB0,
    Matrix.mul_apply] at h11

end

end ChemLean.Lande.Examples
