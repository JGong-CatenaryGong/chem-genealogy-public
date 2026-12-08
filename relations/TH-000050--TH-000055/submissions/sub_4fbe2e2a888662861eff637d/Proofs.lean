/-
  ChemRelation — proofs for the Hückel / Rayleigh–Ritz relation.

  【中文】本文件证明：
  * 在显式桥下，左端久期矩阵 `H - E·S` 与右端 Hückel 久期矩阵 `H - E·1` 相同，
    因此久期根谓词与久期方程互为翻译；
  * Hückel 的三个显式 LCAO 向量是左端的久期解，且其 Rayleigh 商恰等于对应的
    Hückel 轨道能量；
  * 烯丙基的 π 总能量等于占据数加权的 Rayleigh 商之和；
  * 三碳链 Hückel 矩阵有一个完备正交归一特征基，因此左端的变分上界定理可以
    直接应用于 Hückel 模型，重新得到 $E_+\le E$（右端的最小根定理）；
  * 桥前提 $S=1$ 不可省略：给出一个非正交基的反例。

  【English】This file proves:
  * under the explicit bridge, the left secular matrix `H - E·S` coincides with
    the right Hückel secular matrix `H - E·1`, so the secular-root predicate
    and the secular equation translate into each other;
  * the three explicit Hückel LCAO vectors are left secular solutions and their
    Rayleigh quotients equal the corresponding Hückel orbital energies;
  * the allyl total π energy equals the occupation-weighted sum of Rayleigh
    quotients;
  * the three-carbon-chain Hückel matrix has a complete orthonormal eigenbasis,
    so the left endpoint's variational upper-bound theorem applies directly to
    the Hückel model and re-derives $E_+\le E$ (the right endpoint's minimal
    root theorem);
  * the bridge premise $S=1$ cannot be dropped: a non-orthonormal-basis
    counterexample is given.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Definitions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Matrix

namespace ChemRelation

/-! ### Translating the secular problem -/

/-- 【中文】桥下的久期矩阵恒等式：左端 $H-ES$ 等于右端 Hückel 的
$\alpha 1+\beta A-E\,1$。

[English] Secular-matrix identity under the bridge: the left `H - E·S` equals
the right Hückel matrix $\alpha 1+\beta A-E\,1$. -/
theorem bridge_secularMatrix (B : RitzHückelBridge) (E : ℝ) :
    LinearVariation.secularMatrix B.A B.F E =
      HMO.secularMatrix (HMO.chain3 B.P) E := by
  rw [LinearVariation.secularMatrix, HMO.secularMatrix, HMO.overlapMatrix, B.hH, B.hS]

/-- 【中文】桥下久期根谓词的翻译：左端 `IsSecularRoot` 与右端 `SecularEquation`
是同一个条件。

[English] Translation of the secular-root predicate: the left
`IsSecularRoot` and the right `SecularEquation` are the same condition. -/
theorem bridge_isSecularRoot_iff (B : RitzHückelBridge) (E : ℝ) :
    LinearVariation.IsSecularRoot B.A B.F E ↔
      HMO.SecularEquation (HMO.chain3 B.P) E := by
  rw [LinearVariation.IsSecularRoot, HMO.SecularEquation, HMO.secularDet,
    bridge_secularMatrix]

/-- 【中文】桥下久期方程组的翻译：左端 `(H-ES)c=0` 与右端
`(H-E·1)c=0` 是同一个线性方程组。

[English] Translation of the secular linear system: the left `(H-ES)c=0`
and the right `(H-E·1)c=0` are the same system. -/
theorem bridge_isSecularSolution_iff (B : RitzHückelBridge) (E : ℝ)
    (c : Fin 3 → ℝ) :
    LinearVariation.IsSecularSolution B.A B.F E c ↔
      HMO.secularMatrix (HMO.chain3 B.P) E *ᵥ c = 0 := by
  rw [LinearVariation.IsSecularSolution, bridge_secularMatrix]

/-- 【中文】规范桥下的久期矩阵恒等式。

[English] Secular-matrix identity on the canonical bridge. -/
theorem secularMatrix_ritz (P : HMO.HückelParameters) (E : ℝ) :
    LinearVariation.secularMatrix (ritzHamiltonian P) ritzBasis E =
      HMO.secularMatrix (HMO.chain3 P) E :=
  bridge_secularMatrix (canonicalBridge P) E

/-- 【中文】规范桥下的久期根谓词翻译。

[English] Secular-root predicate translation on the canonical bridge. -/
theorem isSecularRoot_ritz_iff (P : HMO.HückelParameters) (E : ℝ) :
    LinearVariation.IsSecularRoot (ritzHamiltonian P) ritzBasis E ↔
      HMO.SecularEquation (HMO.chain3 P) E :=
  bridge_isSecularRoot_iff (canonicalBridge P) E

/-- 【中文】规范桥下的久期方程组翻译。

[English] Secular-system translation on the canonical bridge. -/
theorem isSecularSolution_ritz_iff (P : HMO.HückelParameters) (E : ℝ)
    (c : Fin 3 → ℝ) :
    LinearVariation.IsSecularSolution (ritzHamiltonian P) ritzBasis E c ↔
      HMO.secularMatrix (HMO.chain3 P) E *ᵥ c = 0 :=
  bridge_isSecularSolution_iff (canonicalBridge P) E c

/-! ### Overlap denominators of the explicit LCAO vectors -/

/-- 【中文】桥下重叠分母化为系数向量的欧氏范数平方。

[English] Under the bridge the overlap denominator reduces to the squared
Euclidean norm of the coefficient vector. -/
theorem bridge_overlapDenominator (B : RitzHückelBridge) (c : Fin 3 → ℝ) :
    LinearVariation.overlapDenominator B.F c = c ⬝ᵥ c := by
  rw [LinearVariation.overlapDenominator_eq, B.hS, Matrix.one_mulVec]

/-- 【中文】`psiPlus` 的重叠分母为 $1$。

[English] The overlap denominator of `psiPlus` is $1$. -/
theorem bridge_overlapDenominator_psiPlus (B : RitzHückelBridge) :
    LinearVariation.overlapDenominator B.F HMO.psiPlus = 1 := by
  rw [bridge_overlapDenominator]
  simpa [dotProduct] using HMO.psiPlus_normalized

/-- 【中文】`psiZero` 的重叠分母为 $1$。

[English] The overlap denominator of `psiZero` is $1$. -/
theorem bridge_overlapDenominator_psiZero (B : RitzHückelBridge) :
    LinearVariation.overlapDenominator B.F HMO.psiZero = 1 := by
  rw [bridge_overlapDenominator]
  simpa [dotProduct] using HMO.psiZero_normalized

/-- 【中文】`psiMinus` 的重叠分母为 $1$。

[English] The overlap denominator of `psiMinus` is $1$. -/
theorem bridge_overlapDenominator_psiMinus (B : RitzHückelBridge) :
    LinearVariation.overlapDenominator B.F HMO.psiMinus = 1 := by
  rw [bridge_overlapDenominator]
  simpa [dotProduct] using HMO.psiMinus_normalized

/-- 【中文】规范基下 `psiPlus` 的重叠分母为 $1$。

[English] The overlap denominator of `psiPlus` in the canonical basis is $1$. -/
theorem overlapDenominator_ritz_psiPlus :
    LinearVariation.overlapDenominator ritzBasis HMO.psiPlus = 1 := by
  rw [LinearVariation.overlapDenominator_eq, overlapMatrix_ritz, Matrix.one_mulVec]
  simpa [dotProduct] using HMO.psiPlus_normalized

/-- 【中文】规范基下 `psiZero` 的重叠分母为 $1$。

[English] The overlap denominator of `psiZero` in the canonical basis is $1$. -/
theorem overlapDenominator_ritz_psiZero :
    LinearVariation.overlapDenominator ritzBasis HMO.psiZero = 1 := by
  rw [LinearVariation.overlapDenominator_eq, overlapMatrix_ritz, Matrix.one_mulVec]
  simpa [dotProduct] using HMO.psiZero_normalized

/-- 【中文】规范基下 `psiMinus` 的重叠分母为 $1$。

[English] The overlap denominator of `psiMinus` in the canonical basis is $1$. -/
theorem overlapDenominator_ritz_psiMinus :
    LinearVariation.overlapDenominator ritzBasis HMO.psiMinus = 1 := by
  rw [LinearVariation.overlapDenominator_eq, overlapMatrix_ritz, Matrix.one_mulVec]
  simpa [dotProduct] using HMO.psiMinus_normalized

/-! ### Hückel LCAO vectors as Rayleigh–Ritz secular solutions -/

/-- 【中文】`psiPlus` 是桥下能量为 $E_+$ 的久期解。

[English] `psiPlus` is a secular solution at energy $E_+$ under the bridge. -/
theorem bridge_solution_psiPlus (B : RitzHückelBridge) :
    LinearVariation.IsSecularSolution B.A B.F (HMO.Eplus B.P) HMO.psiPlus := by
  rw [bridge_isSecularSolution_iff]
  rw [HMO.secularMatrix, HMO.overlapMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, HMO.chain3_mulVec_psiPlus, sub_self]

/-- 【中文】`psiZero` 是桥下能量为 $E_0$ 的久期解。

[English] `psiZero` is a secular solution at energy $E_0$ under the bridge. -/
theorem bridge_solution_psiZero (B : RitzHückelBridge) :
    LinearVariation.IsSecularSolution B.A B.F (HMO.Ezero B.P) HMO.psiZero := by
  rw [bridge_isSecularSolution_iff]
  rw [HMO.secularMatrix, HMO.overlapMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, HMO.chain3_mulVec_psiZero, sub_self]

/-- 【中文】`psiMinus` 是桥下能量为 $E_-$ 的久期解。

[English] `psiMinus` is a secular solution at energy $E_-$ under the bridge. -/
theorem bridge_solution_psiMinus (B : RitzHückelBridge) :
    LinearVariation.IsSecularSolution B.A B.F (HMO.Eminus B.P) HMO.psiMinus := by
  rw [bridge_isSecularSolution_iff]
  rw [HMO.secularMatrix, HMO.overlapMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, HMO.chain3_mulVec_psiMinus, sub_self]

/-- 【中文】`psiPlus` 的 Rayleigh 商等于 Hückel 根 $E_+$。

[English] The Rayleigh quotient of `psiPlus` equals the Hückel root $E_+$. -/
theorem bridge_variationalEnergy_psiPlus (B : RitzHückelBridge) :
    LinearVariation.variationalEnergy B.A B.F HMO.psiPlus = HMO.Eplus B.P := by
  exact LinearVariation.variationalEnergy_eq_of_secular B.hA B.F HMO.psiPlus (HMO.Eplus B.P)
    (by rw [bridge_overlapDenominator_psiPlus]; norm_num)
    (bridge_solution_psiPlus B)

/-- 【中文】`psiZero` 的 Rayleigh 商等于 Hückel 根 $E_0$。

[English] The Rayleigh quotient of `psiZero` equals the Hückel root $E_0$. -/
theorem bridge_variationalEnergy_psiZero (B : RitzHückelBridge) :
    LinearVariation.variationalEnergy B.A B.F HMO.psiZero = HMO.Ezero B.P := by
  exact LinearVariation.variationalEnergy_eq_of_secular B.hA B.F HMO.psiZero (HMO.Ezero B.P)
    (by rw [bridge_overlapDenominator_psiZero]; norm_num)
    (bridge_solution_psiZero B)

/-- 【中文】`psiMinus` 的 Rayleigh 商等于 Hückel 根 $E_-$。

[English] The Rayleigh quotient of `psiMinus` equals the Hückel root $E_-$. -/
theorem bridge_variationalEnergy_psiMinus (B : RitzHückelBridge) :
    LinearVariation.variationalEnergy B.A B.F HMO.psiMinus = HMO.Eminus B.P := by
  exact LinearVariation.variationalEnergy_eq_of_secular B.hA B.F HMO.psiMinus (HMO.Eminus B.P)
    (by rw [bridge_overlapDenominator_psiMinus]; norm_num)
    (bridge_solution_psiMinus B)

/-- 【中文】烯丙基 π 总能量等于占据数加权的 Rayleigh 商之和：
$E_\pi=2E_\phi(\psi_+)+1E_\phi(\psi_0)+0E_\phi(\psi_-)$。

[English] The allyl total π energy equals the occupation-weighted sum of
Rayleigh quotients:
$E_\pi=2E_\phi(\psi_+)+1E_\phi(\psi_0)+0E_\phi(\psi_-)$. -/
theorem bridge_totalPiEnergy_eq (B : RitzHückelBridge) :
    HMO.totalPiEnergy (HMO.orbitalEnergies B.P) HMO.occupationAllyl =
      2 * LinearVariation.variationalEnergy B.A B.F HMO.psiPlus +
      1 * LinearVariation.variationalEnergy B.A B.F HMO.psiZero := by
  rw [bridge_variationalEnergy_psiPlus, bridge_variationalEnergy_psiZero]
  simp [HMO.totalPiEnergy, HMO.orbitalEnergies, HMO.occupationAllyl, HMO.Eplus,
    HMO.Ezero, HMO.Eminus, Fin.sum_univ_three]


/-! ### A complete orthonormal eigenbasis of the three-carbon-chain Hückel matrix -/

/-- 【中文】三碳链 Hückel 矩阵的显式特征向量矩阵：第 `k` 行为
`psiPlus`、`psiZero`、`psiMinus`。

[English] The explicit eigenvector matrix of the three-carbon-chain Hückel
matrix: row `k` is `psiPlus`, `psiZero`, `psiMinus`. -/
noncomputable def hückelEigenrows : Matrix (Fin 3) (Fin 3) ℝ :=
  fun k i => if k = 0 then HMO.psiPlus i else if k = 1 then HMO.psiZero i else HMO.psiMinus i

/-- 【中文】特征向量矩阵的行是正交归一的：$U U^{\mathsf T}=1$。

[English] The rows of the eigenvector matrix are orthonormal:
$U U^{\mathsf T}=1$. -/
theorem hückelEigenrows_mul_transpose :
    hückelEigenrows * hückelEigenrowsᵀ = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hückelEigenrows, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, HMO.psiPlus, HMO.psiZero, HMO.psiMinus] <;>
    field_simp <;> norm_num [HMO.sqrt2_pow_two]

/-- 【中文】三个显式 LCAO 向量两两正交且归一。

[English] The three explicit LCAO vectors are pairwise orthogonal and
normalised. -/
theorem hückelEigenrows_orthonormal (i j : Fin 3) :
    hückelEigenrows i ⬝ᵥ hückelEigenrows j = if i = j then 1 else 0 := by
  have h := congrFun (congrFun hückelEigenrows_mul_transpose i) j
  simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply] using h

/-- 【中文】特征向量矩阵第 0 行是 `psiPlus`。

[English] Row 0 of the eigenvector matrix is `psiPlus`. -/
theorem hückelEigenrows_zero : hückelEigenrows (0 : Fin 3) = HMO.psiPlus := by
  funext i
  fin_cases i <;> simp [hückelEigenrows]

/-- 【中文】特征向量矩阵第 1 行是 `psiZero`。

[English] Row 1 of the eigenvector matrix is `psiZero`. -/
theorem hückelEigenrows_one : hückelEigenrows (1 : Fin 3) = HMO.psiZero := by
  funext i
  fin_cases i <;> simp [hückelEigenrows]

/-- 【中文】特征向量矩阵第 2 行是 `psiMinus`。

[English] Row 2 of the eigenvector matrix is `psiMinus`. -/
theorem hückelEigenrows_two : hückelEigenrows (2 : Fin 3) = HMO.psiMinus := by
  funext i
  fin_cases i <;> simp [hückelEigenrows]

/-- 【中文】轨道能量列表的第 0 项是 $E_+$。

[English] Entry 0 of the orbital-energy list is $E_+$. -/
theorem orbitalEnergies_zero (P : HMO.HückelParameters) :
    HMO.orbitalEnergies P (0 : Fin 3) = HMO.Eplus P := by
  simp [HMO.orbitalEnergies]

/-- 【中文】轨道能量列表的第 1 项是 $E_0$。

[English] Entry 1 of the orbital-energy list is $E_0$. -/
theorem orbitalEnergies_one (P : HMO.HückelParameters) :
    HMO.orbitalEnergies P (1 : Fin 3) = HMO.Ezero P := by
  simp [HMO.orbitalEnergies]

/-- 【中文】轨道能量列表的第 2 项是 $E_-$。

[English] Entry 2 of the orbital-energy list is $E_-$. -/
theorem orbitalEnergies_two (P : HMO.HückelParameters) :
    HMO.orbitalEnergies P (2 : Fin 3) = HMO.Eminus P := by
  simp [HMO.orbitalEnergies]

/-- 【中文】三个显式 LCAO 向量构成完备基：任意系数向量都可展开为
$x=\sum_k (\psi_k\cdot x)\,\psi_k$。

[English] The three explicit LCAO vectors form a complete basis: every
coefficient vector expands as
$x=\sum_k (\psi_k\cdot x)\,\psi_k$. -/
theorem hückelEigenrows_complete (x : Fin 3 → ℝ) :
    x = ∑ k, (hückelEigenrows k ⬝ᵥ x) • hückelEigenrows k := by
  have hUU : hückelEigenrowsᵀ * hückelEigenrows = (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    mul_eq_one_comm.2 hückelEigenrows_mul_transpose
  calc x = (hückelEigenrowsᵀ * hückelEigenrows) *ᵥ x := by
        rw [hUU, Matrix.one_mulVec]
    _ = hückelEigenrowsᵀ *ᵥ (hückelEigenrows *ᵥ x) := by
        rw [Matrix.mulVec_mulVec]
    _ = Matrix.vecMul (hückelEigenrows *ᵥ x) hückelEigenrows := by
        rw [Matrix.mulVec_transpose]
    _ = ∑ k, (hückelEigenrows k ⬝ᵥ x) • hückelEigenrows k := by
        funext i
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.sum_apply, smul_eq_mul,
          mul_comm]


/-- 【中文】显式特征向量矩阵的每一行都满足 Hückel 本征方程。

[English] Every row of the explicit eigenvector matrix satisfies the Hückel
eigenvalue equation. -/
theorem hückelEigenrows_eigen (P : HMO.HückelParameters) (k : Fin 3) :
    HMO.chain3 P *ᵥ hückelEigenrows k =
      HMO.orbitalEnergies P k • hückelEigenrows k := by
  fin_cases k
  · change HMO.chain3 P *ᵥ hückelEigenrows (0 : Fin 3) =
      HMO.orbitalEnergies P (0 : Fin 3) • hückelEigenrows (0 : Fin 3)
    rw [hückelEigenrows_zero, orbitalEnergies_zero]
    exact HMO.chain3_mulVec_psiPlus P
  · change HMO.chain3 P *ᵥ hückelEigenrows (1 : Fin 3) =
      HMO.orbitalEnergies P (1 : Fin 3) • hückelEigenrows (1 : Fin 3)
    rw [hückelEigenrows_one, orbitalEnergies_one]
    exact HMO.chain3_mulVec_psiZero P
  · change HMO.chain3 P *ᵥ hückelEigenrows (2 : Fin 3) =
      HMO.orbitalEnergies P (2 : Fin 3) • hückelEigenrows (2 : Fin 3)
    rw [hückelEigenrows_two, orbitalEnergies_two]
    exact HMO.chain3_mulVec_psiMinus P

/-- 【中文】把三碳链 Hückel 矩阵的显式谱打包成左端的 `SpectralResolution`：
能量为 `orbitalEnergies`，特征向量为三个显式 LCAO 向量。`β<0` 保证
$E_+$ 是最低能级。

[English] Package the explicit spectrum of the three-carbon-chain Hückel
matrix as the left endpoint's `SpectralResolution`: the energies are
`orbitalEnergies` and the eigenvectors are the three explicit LCAO vectors.
`β<0` guarantees that $E_+$ is the lowest level. -/
noncomputable def chain3SpectralResolution (P : HMO.HückelParameters) (hβ : P.beta < 0) :
    LinearVariation.SpectralResolution (HMO.chain3 P) where
  dim_pos := by norm_num
  energy := HMO.orbitalEnergies P
  ground := by
    intro k
    have h := HMO.chain3_energy_order P hβ
    fin_cases k
    · simp [HMO.orbitalEnergies]
    · simp [HMO.orbitalEnergies]
      exact le_of_lt h.1
    · simp [HMO.orbitalEnergies]
      exact le_of_lt (lt_trans h.1 h.2)
  eigenvec := fun k => hückelEigenrows k
  orthonorm := hückelEigenrows_orthonormal
  eigen := hückelEigenrows_eigen P
  complete := hückelEigenrows_complete

/-- 【中文】`chain3SpectralResolution` 的基态能量就是 $E_+$。

[English] The ground energy of `chain3SpectralResolution` is $E_+$. -/
theorem chain3SpectralResolution_ground (P : HMO.HückelParameters) (hβ : P.beta < 0) :
    (chain3SpectralResolution P hβ).energy (chain3SpectralResolution P hβ).lowest
      = HMO.Eplus P := by
  simp [chain3SpectralResolution, LinearVariation.SpectralResolution.lowest,
    HMO.orbitalEnergies]

/-- 【中文】**左端变分上界定理在 Hückel 模型中的特化**：在 $\beta<0$ 下，
每个 Hückel 久期根 $E$ 都不低于 $E_+$。这正是右端的 `chain3_ground_le_all_roots`，
但这里是通过左端的 `secular_root_ge_exact_ground` 与显式谱分解得到的。

[English] **Specialisation of the left endpoint's variational upper-bound
theorem to the Hückel model**: for $\beta<0$, every Hückel secular root $E$ is
at least $E_+$.  This is exactly the right endpoint's
`chain3_ground_le_all_roots`, obtained here through the left endpoint's
`secular_root_ge_exact_ground` and the explicit spectral decomposition. -/
theorem hückel_ground_le_of_ritz (P : HMO.HückelParameters) (hβ : P.beta < 0)
    {E : ℝ} (hE : HMO.SecularEquation (HMO.chain3 P) E) :
    HMO.Eplus P ≤ E := by
  let R := chain3SpectralResolution P hβ
  have hRval : R.energy R.lowest = HMO.Eplus P :=
    chain3SpectralResolution_ground P hβ
  have hroot := (HMO.chain3_SecularEquation_iff P E).mp hE
  rcases hroot with rfl | rfl | rfl
  · have h := LinearVariation.secular_root_ge_exact_ground
      (A := HMO.chain3 P) (isSymm_ritz P) R ritzBasis HMO.psiPlus (HMO.Eplus P)
      (by
        rw [overlapDenominator_ritz_psiPlus]
        norm_num)
      (bridge_solution_psiPlus (canonicalBridge P))
    rwa [hRval] at h
  · have h := LinearVariation.secular_root_ge_exact_ground
      (A := HMO.chain3 P) (isSymm_ritz P) R ritzBasis HMO.psiZero (HMO.Ezero P)
      (by
        rw [overlapDenominator_ritz_psiZero]
        norm_num)
      (bridge_solution_psiZero (canonicalBridge P))
    rwa [hRval] at h
  · have h := LinearVariation.secular_root_ge_exact_ground
      (A := HMO.chain3 P) (isSymm_ritz P) R ritzBasis HMO.psiMinus (HMO.Eminus P)
      (by
        rw [overlapDenominator_ritz_psiMinus]
        norm_num)
      (bridge_solution_psiMinus (canonicalBridge P))
    rwa [hRval] at h

end ChemRelation
