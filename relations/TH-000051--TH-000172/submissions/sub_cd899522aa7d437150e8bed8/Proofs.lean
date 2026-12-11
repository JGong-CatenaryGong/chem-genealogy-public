/-
  Proofs for the relation between TH-000051 and TH-000172.

  The quantitative bridge proved here is: the operator norm `opNorm hB` that
  appears on the right-hand side of Weyl's stability inequality also bounds the
  magnitude of the left-hand Rayleigh–Schrödinger first-order energy, and the
  first-order shift lies between the extreme eigenvalues `E_1(H')` and `E_N(H')`
  used by Weyl's inequality.

  此处证明的定量桥接是：Weyl 稳定性不等式右端的算符范数 `opNorm hB` 同时界住
  左工件 Rayleigh–Schrödinger 一级能量的大小；一级移动位于 Weyl 不等式所用
  的极端本征值 `E_1(H')` 与 `E_N(H')` 之间。
-/
import Definitions

set_option maxHeartbeats 1000000

open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate

namespace ChemRelation

variable {N : ℕ}

/-- Spectral upper bound for the Rayleigh quotient of a Hermitian matrix.

  对 Hermitian 矩阵的 Rayleigh 商给出谱上界。 -/
lemma inner_re_le_energy_top (hN : 1 ≤ N)
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    (x : EuclideanSpace ℂ (Fin N)) :
    (⟪x, B.toEuclideanLin x⟫_ℂ).re ≤ ChemLean.WeylHerm.energy hB N * ‖x‖ ^ 2 := by
  classical
  have htop : ChemLean.WeylHerm.energy hB N = ChemLean.WeylHerm.lam hB 0 hN := by
    rw [ChemLean.WeylHerm.energy_eq (show 1 ≤ N by omega) (le_refl N)]
    simp only [Nat.sub_self]
  rw [htop]
  let hT := ChemLean.WeylHerm.toSymm hB
  let hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N :=
    finrank_euclideanSpace_fin
  let bb := hT.eigenvectorBasis hn
  have hexp : (⟪x, B.toEuclideanLin x⟫_ℂ).re
      = ∑ i, hT.eigenvalues hn i * ‖bb.repr x i‖ ^ 2 :=
    ChemLean.WeylHerm.inner_re_eq_sum hT hn x
  have hnorm : ‖x‖ ^ 2 = ∑ i, ‖bb.repr x i‖ ^ 2 := by
    rw [← bb.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  rw [hexp, hnorm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hle : hT.eigenvalues hn i ≤ hT.eigenvalues hn (⟨0, hN⟩ : Fin N) :=
    hT.eigenvalues_antitone hn (by simp only [Fin.le_def]; omega)
  have hw : 0 ≤ ‖bb.repr x i‖ ^ 2 := sq_nonneg _
  have hlam : ChemLean.WeylHerm.lam hB 0 hN =
      hT.eigenvalues hn (⟨0, hN⟩ : Fin N) := rfl
  rw [hlam]
  nlinarith

/-- Spectral lower bound for the Rayleigh quotient of a Hermitian matrix.

  对 Hermitian 矩阵的 Rayleigh 商给出谱下界。 -/
lemma energy_ground_le_inner_re (hN : 1 ≤ N)
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    (x : EuclideanSpace ℂ (Fin N)) :
    ChemLean.WeylHerm.energy hB 1 * ‖x‖ ^ 2 ≤ (⟪x, B.toEuclideanLin x⟫_ℂ).re := by
  classical
  have hbot : ChemLean.WeylHerm.energy hB 1 =
      ChemLean.WeylHerm.lam hB (N - 1) (by omega) :=
    ChemLean.WeylHerm.energy_eq (by omega) (by omega)
  rw [hbot]
  let hT := ChemLean.WeylHerm.toSymm hB
  let hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N :=
    finrank_euclideanSpace_fin
  let bb := hT.eigenvectorBasis hn
  have hexp : (⟪x, B.toEuclideanLin x⟫_ℂ).re
      = ∑ i, hT.eigenvalues hn i * ‖bb.repr x i‖ ^ 2 :=
    ChemLean.WeylHerm.inner_re_eq_sum hT hn x
  have hnorm : ‖x‖ ^ 2 = ∑ i, ‖bb.repr x i‖ ^ 2 := by
    rw [← bb.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  rw [hexp, hnorm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hle : hT.eigenvalues hn (⟨N - 1, by omega⟩ : Fin N) ≤ hT.eigenvalues hn i :=
    hT.eigenvalues_antitone hn (by simp only [Fin.le_def]; omega)
  have hw : 0 ≤ ‖bb.repr x i‖ ^ 2 := sq_nonneg _
  have hlam : ChemLean.WeylHerm.lam hB (N - 1) (by omega) =
      hT.eigenvalues hn (⟨N - 1, by omega⟩ : Fin N) := rfl
  rw [hlam]
  nlinarith

/-- The Rayleigh–Schrödinger first-order shift lies in the spectral range of
the perturbation, where the endpoints are exactly Weyl's `E_1(H')` and `E_N(H')`.

  Rayleigh–Schrödinger 一级移动位于微扰的谱范围内，其端点是 Weyl 的
  `E_1(H')` 与 `E_N(H')`。 -/
theorem firstOrderShift_mem_spectral_range (hN : 1 ≤ N)
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (n : Fin N) :
    ChemLean.WeylHerm.energy hB 1 ≤ NDPT.firstOrderShift (perturbationOp B) b n ∧
      NDPT.firstOrderShift (perturbationOp B) b n ≤ ChemLean.WeylHerm.energy hB N := by
  have hx : ‖b n‖ = 1 := b.norm_eq_one n
  constructor
  · have h := energy_ground_le_inner_re hN hB (b n)
    simpa [NDPT.firstOrderShift, NDPT.firstOrderEnergy, NDPT.matrixElement,
      perturbationOp, hx] using h
  · have h := inner_re_le_energy_top hN hB (b n)
    simpa [NDPT.firstOrderShift, NDPT.firstOrderEnergy, NDPT.matrixElement,
      perturbationOp, hx] using h

/-- The Weyl operator norm bounds the magnitude of the Rayleigh–Schrödinger
first-order energy.

  Weyl 算符范数界住 Rayleigh–Schrödinger 一级能量的大小。 -/
theorem firstOrderEnergy_norm_le_opNorm (hN : 1 ≤ N)
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (n : Fin N) :
    ‖NDPT.firstOrderEnergy (perturbationOp B) b n‖ ≤ ChemLean.WeylHerm.opNorm hB := by
  have hmem := firstOrderShift_mem_spectral_range hN hB b n
  have hz : ((NDPT.firstOrderShift (perturbationOp B) b n : ℝ) : ℂ)
      = NDPT.firstOrderEnergy (perturbationOp B) b n :=
    NDPT.firstOrderEnergy_eq_shift (bridgePremise_of_isHermitian hB) b n
  rw [← hz, Complex.norm_real, Real.norm_eq_abs]
  unfold ChemLean.WeylHerm.opNorm
  exact ChemLean.WeylHerm.abs_le_max_abs_of_le hmem.1 hmem.2

/-- **Main relation theorem.**  In the shared finite-dimensional Hermitian model,
Weyl's nonperturbative stability bound and the Rayleigh–Schrödinger first-order
coefficient coexist: Weyl's operator norm bounds the first-order coefficient,
and the coefficient lies in Weyl's spectral range.

  **主关系定理。** 在共享的有限维 Hermitian 模型中，Weyl 的非微扰稳定性界与
  Rayleigh–Schrödinger 一级系数共存：Weyl 算符范数界住一级系数，且该系数位于
  Weyl 谱范围内。 -/
theorem result (hN : 1 ≤ N)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) (n : Fin N) :
    (∀ k, 1 ≤ k → k ≤ N →
      |ChemLean.WeylHerm.energy (hA.add hB) k - ChemLean.WeylHerm.energy hA k|
        ≤ ChemLean.WeylHerm.opNorm hB) ∧
    (ChemLean.WeylHerm.energy hB 1 ≤ NDPT.firstOrderShift (perturbationOp B) b n ∧
      NDPT.firstOrderShift (perturbationOp B) b n ≤ ChemLean.WeylHerm.energy hB N) ∧
    (NDPT.firstOrderEnergy (perturbationOp B) b n).im = 0 ∧
    ‖NDPT.firstOrderEnergy (perturbationOp B) b n‖ ≤ ChemLean.WeylHerm.opNorm hB := by
  refine ⟨?_, firstOrderShift_mem_spectral_range hN hB b n,
    NDPT.firstOrderEnergy_im_zero (bridgePremise_of_isHermitian hB) b n,
    firstOrderEnergy_norm_le_opNorm hN hB b n⟩
  intro k hk1 hkN
  exact ChemLean.WeylHerm.weyl_norm hA hB hN hk1 hkN

end ChemRelation
