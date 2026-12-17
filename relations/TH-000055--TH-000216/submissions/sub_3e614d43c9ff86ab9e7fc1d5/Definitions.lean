/-
  ChemRelation — Definitions.lean

  Bridge definitions and symbol mappings between
    TH-000055  HMO  (Hückel Molecular-Orbital Theory, version 3)
    TH-000216  SCI  (Selected-CI Second-Order Determinant Selection Criterion, version 1)

  【中文】本文件建立两理论之间唯一的桥接解释：
  * 把 HMO 的三碳链 Hückel 矩阵 `HMO.chain3 P` 解释为三维实欧氏空间
    `EuclideanSpace ℝ (Fin 3)` 上的连续线性算符 `hückelOp P`（`Matrix.toEuclideanLin`）；
  * 证明该算符对称、其二次型等于 Hückel 矩阵二次型、其 Euclidean 范数平方为系数平方和。
  这些事实打包成 `bridgePremise P` 并由 `bridgePremise_holds` 在 Lean 中证出（discharged）。
  桥接只发生在“有限维实对称算符 + Rayleigh 商”这一层面，不把 HMO 的单电子有效
  Hamiltonian 认同为 SCI 的多电子 `FullCIModel.quadForm`（见 Statements.lean 的排除引理）。

  【English】This file sets up the only bridge interpretation used by the package:
  * the three-carbon-chain Hückel matrix `HMO.chain3 P` is interpreted as the continuous
    linear operator `hückelOp P` on the real Euclidean space `EuclideanSpace ℝ (Fin 3)`
    via `Matrix.toEuclideanLin`;
  * we prove that this operator is symmetric, that its quadratic form is the Hückel matrix
    quadratic form, and that the Euclidean norm-squared is the sum of squared coefficients.
  These facts are bundled in `bridgePremise P` and proved in `bridgePremise_holds`
  (discharged). The bridge is purely at the level of “finite-dimensional real symmetric
  operator + Rayleigh quotient”; it does NOT identify the HMO one-electron effective
  Hamiltonian with the SCI many-electron `FullCIModel.quadForm` (see the exclusion lemma in
  Statements.lean).
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace ChemRelation

open scoped BigOperators
open Matrix
open HMO SCI

/-! ### Bridge symbol: the 3-dimensional Euclidean space and the Hückel operator -/

/-- The 3-dimensional real Euclidean spaces of LCAO coefficient vectors on which the
three-carbon-chain Hückel Hamiltonian acts. -/
abbrev HückelSpace := EuclideanSpace ℝ (Fin 3)

/-- Bridge symbol mapping B1: the Hückel secular matrix `HMO.chain3 P` acts as the
continuous linear operator `hückelOp P` on `HückelSpace` via `Matrix.toEuclideanLin`. -/
noncomputable def hückelOp (P : HMO.HückelParameters) : HückelSpace →L[ℝ] HückelSpace :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (HMO.chain3 P))

/-- The basis vector `WithLp.toLp 2 v` of `HückelSpace` attached to a coefficient vector
`v : Fin 3 → ℝ`. -/
noncomputable def hückelVec (v : Fin 3 → ℝ) : HückelSpace := WithLp.toLp 2 v

/-- The image of the Hückel bonding eigenvector `HMO.psiPlus` in `HückelSpace`. -/
noncomputable def psiPlusVec : HückelSpace := hückelVec HMO.psiPlus

/-- The image of the Hückel non-bonding eigenvector `HMO.psiZero` in `HückelSpace`. -/
noncomputable def psiZeroVec : HückelSpace := hückelVec HMO.psiZero

/-! ### Matrix entries of the three-carbon chain -/

lemma chain3_entry_00 (P : HMO.HückelParameters) : HMO.chain3 P 0 0 = P.alpha :=
  HMO.card_coulomb_integral P 0

lemma chain3_entry_11 (P : HMO.HückelParameters) : HMO.chain3 P 1 1 = P.alpha :=
  HMO.card_coulomb_integral P 1

lemma chain3_entry_22 (P : HMO.HückelParameters) : HMO.chain3 P 2 2 = P.alpha :=
  HMO.card_coulomb_integral P 2

lemma chain3_entry_01 (P : HMO.HückelParameters) : HMO.chain3 P 0 1 = P.beta :=
  (HMO.card_resonance_integral P).1

lemma chain3_entry_12 (P : HMO.HückelParameters) : HMO.chain3 P 1 2 = P.beta :=
  (HMO.card_resonance_integral P).2.1

lemma chain3_entry_02 (P : HMO.HückelParameters) : HMO.chain3 P 0 2 = 0 :=
  (HMO.card_resonance_integral P).2.2

/-- Symmetry of the Hückel matrix, read at the entry `(1,0)`. -/
lemma chain3_entry_10 (P : HMO.HückelParameters) : HMO.chain3 P 1 0 = P.beta := by
  have hsymm : HMO.chain3 P 0 1 = HMO.chain3 P 1 0 := by
    simpa using congr_fun (congr_fun (HMO.hückelMatrix_symm P HMO.chain3_isHückelAdjacency) 1) 0
  rw [← hsymm]
  exact chain3_entry_01 P

/-- Symmetry of the Hückel matrix, read at the entry `(2,1)`. -/
lemma chain3_entry_21 (P : HMO.HückelParameters) : HMO.chain3 P 2 1 = P.beta := by
  have hsymm : HMO.chain3 P 1 2 = HMO.chain3 P 2 1 := by
    simpa using congr_fun (congr_fun (HMO.hückelMatrix_symm P HMO.chain3_isHückelAdjacency) 2) 1
  rw [← hsymm]
  exact chain3_entry_12 P

/-- Symmetry of the Hückel matrix, read at the entry `(2,0)`. -/
lemma chain3_entry_20 (P : HMO.HückelParameters) : HMO.chain3 P 2 0 = 0 := by
  have hsymm : HMO.chain3 P 0 2 = HMO.chain3 P 2 0 := by
    simpa using congr_fun (congr_fun (HMO.hückelMatrix_symm P HMO.chain3_isHückelAdjacency) 2) 0
  rw [← hsymm]
  exact chain3_entry_02 P

/-! ### Basic computations for the bridged operator -/

/-- Component formula for the bridged Hückel operator. -/
lemma hückelOp_apply_apply (P : HMO.HückelParameters) (x : HückelSpace) (i : Fin 3) :
    hückelOp P x i = ∑ j, HMO.chain3 P i j * x j := by
  have h : hückelOp P x = WithLp.toLp 2 (HMO.chain3 P *ᵥ (fun j => x j)) := rfl
  rw [h, PiLp.toLp_apply]
  simp [Matrix.mulVec, dotProduct]

/-- Explicit form of the quadratic form `⟪hückelOp P x, y⟫` on `HückelSpace`. -/
lemma inner_hückelOp_expand (P : HMO.HückelParameters) (x y : HückelSpace) :
    inner ℝ (hückelOp P x) y =
      P.alpha * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) +
        P.beta * ((x 0 * y 1 + x 1 * y 0) + (x 1 * y 2 + x 2 * y 1)) := by
  rw [PiLp.inner_apply]
  simp only [hückelOp_apply_apply, Fin.sum_univ_three, chain3_entry_00, chain3_entry_11,
    chain3_entry_22, chain3_entry_01, chain3_entry_10, chain3_entry_12, chain3_entry_21,
    chain3_entry_02, chain3_entry_20]
  simp [Real.inner_apply]
  ring

/-- Symmetry of the bridged Hückel operator. -/
theorem hückelOp_isSymmetric (P : HMO.HückelParameters) :
    (hückelOp P).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (hückelOp P x) y = inner ℝ x (hückelOp P y)
  rw [inner_hückelOp_expand P x y, ← real_inner_comm x (hückelOp P y), inner_hückelOp_expand P y x]
  ring

/-- Diagonal quadratic form of the bridged Hückel operator. -/
lemma inner_hückelOp_diag (P : HMO.HückelParameters) (x : HückelSpace) :
    inner ℝ (hückelOp P x) x =
      P.alpha * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
        P.beta * (2 * x 0 * x 1 + 2 * x 1 * x 2) := by
  rw [inner_hückelOp_expand P x x]
  ring

/-- Euclidean norm-squared on `HückelSpace` is the sum of squared coordinates. -/
lemma norm_sq_eq_coords (x : HückelSpace) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three]

/-- Action of the bridged operator on the Hückel bonding eigenvector `HMO.psiPlus`. -/
theorem hückelOp_psiPlusVec (P : HMO.HückelParameters) :
    hückelOp P psiPlusVec = HMO.Eplus P • psiPlusVec := by
  ext i
  rw [hückelOp_apply_apply]
  have hmul := congr_fun (HMO.chain3_mulVec_psiPlus P) i
  simpa [psiPlusVec, hückelVec, Matrix.mulVec, dotProduct, Pi.smul_apply] using hmul

/-- Action of the bridged operator on the Hückel non-bonding eigenvector `HMO.psiZero`. -/
theorem hückelOp_psiZeroVec (P : HMO.HückelParameters) :
    hückelOp P psiZeroVec = HMO.Ezero P • psiZeroVec := by
  ext i
  rw [hückelOp_apply_apply]
  have hmul := congr_fun (HMO.chain3_mulVec_psiZero P) i
  simpa [psiZeroVec, hückelVec, Matrix.mulVec, dotProduct, Pi.smul_apply] using hmul

lemma psiPlusVec_ne_zero : psiPlusVec ≠ 0 := by
  intro h
  have h0 := congr_fun (congrArg (fun v : HückelSpace => (fun i => v i)) h) 0
  simp [psiPlusVec, hückelVec, HMO.psiPlus] at h0

lemma psiZeroVec_ne_zero : psiZeroVec ≠ 0 := by
  intro h
  have h0 := congr_fun (congrArg (fun v : HückelSpace => (fun i => v i)) h) 0
  simp [psiZeroVec, hückelVec, HMO.psiZero] at h0

/-- The Rayleigh quotient of the bridged operator as `⟪T x, x⟫ / ‖x‖²`. -/
lemma rayleigh_hückelOp_eq_div (P : HMO.HückelParameters) (x : HückelSpace) :
    (hückelOp P).rayleighQuotient x =
      inner ℝ (hückelOp P x) x / ‖x‖ ^ 2 := by
  simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf]

/-! ### Bridge premise B1 -/

/-- Bridge premise B1 (discharged): the three-carbon-chain Hückel matrix, viewed as a
continuous linear operator on `HückelSpace`, is symmetric; its quadratic form and norm
match the finite-dimensional Euclidean data used in the SCI variational theorems. -/
def bridgePremise (P : HMO.HückelParameters) : Prop :=
  (hückelOp P).toLinearMap.IsSymmetric ∧
    (∀ x : HückelSpace, inner ℝ (hückelOp P x) x =
      P.alpha * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
        P.beta * (2 * x 0 * x 1 + 2 * x 1 * x 2)) ∧
    (∀ x : HückelSpace, ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- The bridge premise B1 holds for every choice of Hückel parameters (discharged). -/
theorem bridgePremise_holds (P : HMO.HückelParameters) : bridgePremise P :=
  ⟨hückelOp_isSymmetric P, inner_hückelOp_diag P, norm_sq_eq_coords⟩

end ChemRelation