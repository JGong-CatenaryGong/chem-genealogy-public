/-
  Main declarations for the relation between TH-000051 and TH-000172.
-/
import Proofs

open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate

namespace ChemRelation

variable {N : ℕ}

/-- **Main declaration.**  Under the shared finite-dimensional Hermitian model,
the right-hand Weyl stability bound holds for every level, the left-hand
Rayleigh–Schrödinger first-order shift lies in Weyl's spectral range, and Weyl's
operator norm bounds the left-hand first-order energy.

  **主声明。** 在共享的有限维 Hermitian 模型下，右工件 Weyl 稳定性界对每个能级
  成立，左工件 Rayleigh–Schrödinger 一级移动位于 Weyl 谱范围内，且 Weyl 算符
  范数界住左工件的一级能量。 -/
theorem Result (hN : 1 ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (n : Fin N) :
    (∀ k, 1 ≤ k → k ≤ N →
      |ChemLean.WeylHerm.energy (hA.add hB) k - ChemLean.WeylHerm.energy hA k|
        ≤ ChemLean.WeylHerm.opNorm hB) ∧
    (ChemLean.WeylHerm.energy hB 1 ≤ NDPT.firstOrderShift (perturbationOp B) b n ∧
      NDPT.firstOrderShift (perturbationOp B) b n ≤ ChemLean.WeylHerm.energy hB N) ∧
    (NDPT.firstOrderEnergy (perturbationOp B) b n).im = 0 ∧
    ‖NDPT.firstOrderEnergy (perturbationOp B) b n‖ ≤ ChemLean.WeylHerm.opNorm hB :=
  result hN hA hB b n

namespace OneDimWitness

open ChemLean.WeylHerm

/-- The standard orthonormal basis of the one-dimensional model space. -/
noncomputable def b1 : OrthonormalBasis (Fin 1) ℂ (EuclideanSpace ℂ (Fin 1)) :=
  EuclideanSpace.basisFun (Fin 1) ℂ

/-- The left-hand first-order energy of the one-dimensional model `H' = [1]` is `1`. -/
theorem firstOrderEnergy_eq_one :
    NDPT.firstOrderEnergy (ChemLean.WeylHerm.OneDim.mat 1).toEuclideanLin b1 0 = 1 := by
  rw [NDPT.firstOrderEnergy, NDPT.matrixElement,
    ChemLean.WeylHerm.OneDim.toEuclideanLin_mat]
  simp [b1]

/-- The left-hand first-order shift of the one-dimensional model is `1`. -/
theorem firstOrderShift_eq_one :
    NDPT.firstOrderShift (ChemLean.WeylHerm.OneDim.mat 1).toEuclideanLin b1 0 = 1 := by
  rw [NDPT.firstOrderShift, firstOrderEnergy_eq_one]
  norm_num

/-- The left-hand second-order correction vanishes in one dimension. -/
theorem secondOrderEnergy_eq_zero :
    NDPT.secondOrderEnergy (fun _ : Fin 1 => (0 : ℝ))
      (ChemLean.WeylHerm.OneDim.mat 1).toEuclideanLin b1 0 = 0 := by
  simp [NDPT.secondOrderEnergy]

/-- The right-hand extreme eigenvalue `E_1([1])` is `1`. -/
theorem weyl_energy_eq_one :
    ChemLean.WeylHerm.energy (ChemLean.WeylHerm.OneDim.mat_hermitian 1) 1 = 1 :=
  ChemLean.WeylHerm.OneDim.energy_mat 1

/-- The right-hand operator norm of `[1]` is `1`. -/
theorem weyl_opNorm_eq_one :
    ChemLean.WeylHerm.opNorm (ChemLean.WeylHerm.OneDim.mat_hermitian 1) = 1 := by
  rw [ChemLean.WeylHerm.opNorm]
  simp [ChemLean.WeylHerm.OneDim.energy_mat]

/-- **Non-empty concrete witness.**  In the one-dimensional shared model both
theories evaluate to explicit numbers: `E^(1) = 1`, `E^(2) = 0`,
`E_1(H') = 1` and `‖H'‖_op = 1`.

  **非空具体见证。** 在一维共享模型中，两个理论都给出显式数值：
  `E^(1) = 1`、`E^(2) = 0`、`E_1(H') = 1`、`‖H'‖_op = 1`。 -/
theorem witness_oneDim :
    NDPT.firstOrderEnergy (ChemLean.WeylHerm.OneDim.mat 1).toEuclideanLin b1 0 = 1 ∧
    NDPT.firstOrderShift (ChemLean.WeylHerm.OneDim.mat 1).toEuclideanLin b1 0 = 1 ∧
    NDPT.secondOrderEnergy (fun _ : Fin 1 => (0 : ℝ))
      (ChemLean.WeylHerm.OneDim.mat 1).toEuclideanLin b1 0 = 0 ∧
    ChemLean.WeylHerm.energy (ChemLean.WeylHerm.OneDim.mat_hermitian 1) 1 = 1 ∧
    ChemLean.WeylHerm.opNorm (ChemLean.WeylHerm.OneDim.mat_hermitian 1) = 1 :=
  ⟨firstOrderEnergy_eq_one, firstOrderShift_eq_one, secondOrderEnergy_eq_zero,
    weyl_energy_eq_one, weyl_opNorm_eq_one⟩

/-- The main declaration instantiated at the concrete one-dimensional model. -/
theorem witness_Result :
    (∀ k, 1 ≤ k → k ≤ 1 →
      |ChemLean.WeylHerm.energy
          ((ChemLean.WeylHerm.OneDim.mat_hermitian 0).add
            (ChemLean.WeylHerm.OneDim.mat_hermitian 1)) k
        - ChemLean.WeylHerm.energy (ChemLean.WeylHerm.OneDim.mat_hermitian 0) k|
        ≤ ChemLean.WeylHerm.opNorm (ChemLean.WeylHerm.OneDim.mat_hermitian 1)) ∧
    (ChemLean.WeylHerm.energy (ChemLean.WeylHerm.OneDim.mat_hermitian 1) 1
        ≤ NDPT.firstOrderShift
            (ChemLean.WeylHerm.OneDim.mat 1).toEuclideanLin b1 0 ∧
      NDPT.firstOrderShift (ChemLean.WeylHerm.OneDim.mat 1).toEuclideanLin b1 0
        ≤ ChemLean.WeylHerm.energy (ChemLean.WeylHerm.OneDim.mat_hermitian 1) 1) ∧
    (NDPT.firstOrderEnergy (ChemLean.WeylHerm.OneDim.mat 1).toEuclideanLin b1 0).im = 0 ∧
    ‖NDPT.firstOrderEnergy (ChemLean.WeylHerm.OneDim.mat 1).toEuclideanLin b1 0‖
      ≤ ChemLean.WeylHerm.opNorm (ChemLean.WeylHerm.OneDim.mat_hermitian 1) :=
  ChemRelation.Result (le_refl 1) (ChemLean.WeylHerm.OneDim.mat_hermitian 0)
    (ChemLean.WeylHerm.OneDim.mat_hermitian 1) b1 0

end OneDimWitness

namespace PremiseGapWitness

/-- A degenerate unperturbed spectrum: the left-hand nondegeneracy premise fails. -/
theorem nondegenerate_premise_false :
    ¬ NDPT.NondegenerateAt (fun _ : Fin 2 => (0 : ℝ)) 0 := by
  intro h
  exact h 1 (by decide) rfl

/-- The right-hand Weyl stability bound still holds on the same degenerate
two-level model, because Weyl's inequality assumes no nondegeneracy.

  在同一个简并二能级模型上，右工件的 Weyl 稳定性界仍然成立，因为 Weyl
  不等式不假设非简并。 -/
theorem weyl_holds_on_degenerate_model :
    ∀ k, 1 ≤ k → k ≤ 2 →
      |ChemLean.WeylHerm.energy
          ((Matrix.isHermitian_zero (n := Fin 2)).add
            (Matrix.isHermitian_zero (n := Fin 2))) k
        - ChemLean.WeylHerm.energy (Matrix.isHermitian_zero (n := Fin 2)) k|
        ≤ ChemLean.WeylHerm.opNorm (Matrix.isHermitian_zero (n := Fin 2)) := by
  intro k hk1 hk2
  exact ChemLean.WeylHerm.weyl_norm (Matrix.isHermitian_zero (n := Fin 2))
    (Matrix.isHermitian_zero (n := Fin 2)) (by norm_num) hk1 hk2

/-- **Premise-dependency witness.**  The left-hand second-order theorem carries
a nondegeneracy hypothesis that the right-hand Weyl bound does not need.

  **前提依赖见证。** 左工件二级定理带有非简并假设，而右工件 Weyl 界不需要它。 -/
theorem premiseGap_witness :
    ¬ NDPT.NondegenerateAt (fun _ : Fin 2 => (0 : ℝ)) 0 ∧
    (∀ k, 1 ≤ k → k ≤ 2 →
      |ChemLean.WeylHerm.energy
          ((Matrix.isHermitian_zero (n := Fin 2)).add
            (Matrix.isHermitian_zero (n := Fin 2))) k
        - ChemLean.WeylHerm.energy (Matrix.isHermitian_zero (n := Fin 2)) k|
        ≤ ChemLean.WeylHerm.opNorm (Matrix.isHermitian_zero (n := Fin 2))) :=
  ⟨nondegenerate_premise_false, weyl_holds_on_degenerate_model⟩

end PremiseGapWitness

end ChemRelation
