/-
  Theory TH-000055 — HMO（Hückel 分子轨道理论 / Hückel Molecular-Orbital Theory）
  Proofs/Core.lean — 核心引理与主定理 / core lemmas and main theorems.

  【中文】本模块证明：
  * 一般 Hückel 矩阵的矩阵元分解 `hückelMatrix_apply/diag/offdiag`、对称性，以及
    “特征向量提升”引理 `hückelMatrix_mulVec_eigen`：若 $Av=\mu v$，则
    $Hv=(\alpha+\beta\mu)v$。这是把邻接矩阵谱平移为 π 轨道能量的结构性引理；
  * 三碳链久期行列式的因式分解 $\det(H-E1)=(\alpha-E)\big((\alpha-E)^2-2\beta^2\big)$
    及其根刻画 $E=\alpha+\sqrt2\beta,\ \alpha,\ \alpha-\sqrt2\beta$；
  * 三个归一化 LCAO 向量的本征方程、$E=\alpha+\sqrt2\beta$ 是久期方程的最小根
    （$\beta<0$ 时）、以及谱的离散阶梯与 kernel `SpectralModel` 的实例化；
  * 烯丙基自由基的 π 总能量、Aufbau 占据单调性、相对于乙烯型定域键的离域能及其正性；
  * π 键级 $p_{01}=1/\sqrt2<1$；
  * 由上述各项组成的主定理 `chain3_hückel_summary`。

  【English】This module proves:
  * the entry decomposition `hückelMatrix_apply/diag/offdiag`, symmetry of general Hückel
    matrices, and the eigenvector-lifting lemma `hückelMatrix_mulVec_eigen`: if $Av=\mu v$ then
    $Hv=(\alpha+\beta\mu)v$, the structural lemma shifting the adjacency spectrum to π orbital
    energies;
  * the factorization of the three-carbon-chain secular determinant
    $\det(H-E1)=(\alpha-E)\big((\alpha-E)^2-2\beta^2\big)$ and its root characterization
    $E=\alpha+\sqrt2\beta,\ \alpha,\ \alpha-\sqrt2\beta$;
  * the eigenvalue equations of the three normalized LCAO vectors, that $E=\alpha+\sqrt2\beta$ is
    the minimal root of the secular equation for $\beta<0$, and the discrete spectral ladder with
    an instance of the kernel `SpectralModel`;
  * the total π energy of the allyl radical, the Aufbau monotonicity of the occupation, the
    delocalization energy relative to an ethylene-like localized bond and its positivity;
  * the π bond order $p_{01}=1/\sqrt2<1$;
  * the combined main theorem `chain3_hückel_summary`.

  Scope / 范围：所有额外前提（$\beta<0$ 的成键符号约定、占据数指定、定域参考态选取）都以显式
  定理假设或显式定义给出，并记录在 `report.json.premise_gaps`。
-/
import Definitions

namespace HMO

open Matrix
open ChemLean.Kernel
open scoped BigOperators

/-! ### General Hückel matrix lemmas / 一般 Hückel 矩阵引理 -/

/-- Hückel 矩阵的矩阵元：对角为 $\alpha+\beta A_{ii}$，非对角为 $\beta A_{ij}$。
The entries of the Hückel matrix: $\alpha+\beta A_{ii}$ on the diagonal and $\beta A_{ij}$ off it. -/
theorem hückelMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (P : HückelParameters) (A : Matrix n n ℝ) (i j : n) :
    hückelMatrix P A i j = if i = j then P.alpha + P.beta * A i j else P.beta * A i j := by
  simp only [hückelMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]

/-- 卡片 $H_{ii}=\alpha$：Hückel 邻接矩阵给出对角元 $\alpha$。
The card's $H_{ii}=\alpha$: a Hückel adjacency matrix yields diagonal entry $\alpha$. -/
theorem hückelMatrix_diag {n : Type*} [Fintype n] [DecidableEq n]
    (P : HückelParameters) {A : Matrix n n ℝ} (hA : IsHückelAdjacency A) (i : n) :
    hückelMatrix P A i i = P.alpha := by
  rw [hückelMatrix_apply]
  simp [hA.diag_zero i]

/-- 卡片 $H_{ij}=\beta A_{ij}$：非对角元是共振积分乘以邻接元。
The card's $H_{ij}=\beta A_{ij}$: off-diagonal entries are the resonance integral times the
adjacency entry. -/
theorem hückelMatrix_offdiag {n : Type*} [Fintype n] [DecidableEq n]
    (P : HückelParameters) {A : Matrix n n ℝ} {i j : n} (hij : i ≠ j) :
    hückelMatrix P A i j = P.beta * A i j := by
  rw [hückelMatrix_apply]
  simp [hij]

/-- 实对称性：Hückel 邻接矩阵给出对称的 Hückel 哈密顿矩阵。
Reality/symmetry: a Hückel adjacency matrix yields a symmetric Hückel Hamiltonian matrix. -/
theorem hückelMatrix_symm {n : Type*} [Fintype n] [DecidableEq n]
    (P : HückelParameters) {A : Matrix n n ℝ} (hA : IsHückelAdjacency A) :
    (hückelMatrix P A).transpose = hückelMatrix P A := by
  ext i j
  rw [Matrix.transpose_apply, hückelMatrix_apply, hückelMatrix_apply, hA.symm j i]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij]

/-- 特征向量提升：若邻接矩阵满足 $Av=\mu v$，则 Hückel 矩阵满足
$Hv=(\alpha+\beta\mu)v$。这把邻接矩阵的谱平移到 π 轨道能量。
Eigenvector lifting: if the adjacency matrix satisfies $Av=\mu v$, then the Hückel matrix
satisfies $Hv=(\alpha+\beta\mu)v$, shifting the adjacency spectrum to the π orbital energies. -/
theorem hückelMatrix_mulVec_eigen {n : Type*} [Fintype n] [DecidableEq n]
    (P : HückelParameters) (A : Matrix n n ℝ) (v : n → ℝ) (μ : ℝ)
    (hv : A *ᵥ v = μ • v) :
    hückelMatrix P A *ᵥ v = (P.alpha + P.beta * μ) • v := by
  rw [hückelMatrix, Matrix.add_mulVec, Matrix.smul_mulVec P.alpha (1 : Matrix n n ℝ) v,
    Matrix.smul_mulVec P.beta A v, Matrix.one_mulVec, hv]
  module

/-- 零重叠矩阵的矩阵元是 Kronecker $\delta$。The overlap-matrix entries are the Kronecker delta. -/
theorem overlapMatrix_apply {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    overlapMatrix n i j = if i = j then 1 else 0 := by
  simp [overlapMatrix, Matrix.one_apply]

/-- 久期矩阵的矩阵元就是卡片的 $H_{ij}-E\delta_{ij}$。
The secular-matrix entries are exactly the card's $H_{ij}-E\delta_{ij}$. -/
theorem secularMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (E : ℝ) (i j : n) :
    secularMatrix H E i j = H i j - (if i = j then E else 0) := by
  simp [secularMatrix, Matrix.sub_apply, Matrix.smul_apply, overlapMatrix, Matrix.one_apply]

/-- 三碳链邻接矩阵满足 Hückel 近似。The three-carbon-chain adjacency matrix satisfies the
Hückel approximations. -/
theorem chain3_isHückelAdjacency : IsHückelAdjacency chain3Adjacency where
  diag_zero i := by fin_cases i <;> norm_num [chain3Adjacency]
  symm i j := by simp only [chain3Adjacency, or_comm]
  entries i j := by
    simp only [chain3Adjacency]
    split <;> simp

/-- 乙烯邻接矩阵满足 Hückel 近似。The ethylene adjacency matrix satisfies the Hückel
approximations. -/
theorem chain2_isHückelAdjacency : IsHückelAdjacency chain2Adjacency where
  diag_zero i := by fin_cases i <;> simp [chain2Adjacency]
  symm i j := by
    simp only [chain2Adjacency]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  entries i j := by
    simp only [chain2Adjacency]
    split <;> simp

/-! ### Three-carbon-chain secular problem / 三碳链久期问题 -/

/-- 三碳链久期行列式的显式因式分解。
The explicit factorization of the three-carbon-chain secular determinant. -/
theorem chain3_secularDet (P : HückelParameters) (E : ℝ) :
    secularDet (chain3 P) E = (P.alpha - E) * ((P.alpha - E)^2 - 2 * P.beta^2) := by
  rw [secularDet, secularMatrix, Matrix.det_fin_three]
  simp [overlapMatrix, chain3, hückelMatrix, chain3Adjacency]
  ring

/-- 把 $\alpha-E$ 的二次因式写成两个线性因式之积。
Rewrites the quadratic factor in $\alpha-E$ as a product of two linear factors. -/
theorem chain3_factor (P : HückelParameters) (E : ℝ) :
    (P.alpha - E) * ((P.alpha - E)^2 - 2 * P.beta^2)
      = (P.alpha - E) * ((P.alpha - E) - Real.sqrt 2 * P.beta)
          * ((P.alpha - E) + Real.sqrt 2 * P.beta) := by
  have h2 : (Real.sqrt 2 * P.beta)^2 = 2 * P.beta^2 := by
    rw [mul_pow, sqrt2_pow_two]
  calc (P.alpha - E) * ((P.alpha - E)^2 - 2 * P.beta^2)
      = (P.alpha - E) * ((P.alpha - E)^2 - (Real.sqrt 2 * P.beta)^2) := by rw [h2]
    _ = _ := by ring

/-- 卡片的三碳链根刻画：久期方程的解恰为
$\alpha+\sqrt2\beta,\ \alpha,\ \alpha-\sqrt2\beta$。
The card's three-carbon-chain root characterization: the secular equation holds exactly for
$\alpha+\sqrt2\beta,\ \alpha,\ \alpha-\sqrt2\beta$. -/
theorem chain3_SecularEquation_iff (P : HückelParameters) (E : ℝ) :
    SecularEquation (chain3 P) E ↔
      E = P.alpha + Real.sqrt 2 * P.beta ∨ E = P.alpha ∨ E = P.alpha - Real.sqrt 2 * P.beta := by
  rw [SecularEquation, chain3_secularDet, chain3_factor]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · right; left; linarith
      · right; right; linarith
    · left; linarith
  · rintro (h | h | h) <;> subst h <;> ring

/-- 成键符号约定 $\beta<0$ 下三个根的能量次序 $E_+<E_0<E_-$。
Energy ordering $E_+<E_0<E_-$ of the three roots under the bonding sign convention $\beta<0$. -/
theorem chain3_energy_order (P : HückelParameters) (hβ : P.beta < 0) :
    Eplus P < Ezero P ∧ Ezero P < Eminus P := by
  constructor
  · simp only [Eplus, Ezero]; nlinarith [sqrt2_pos]
  · simp only [Ezero, Eminus]; nlinarith [sqrt2_pos]

/-- 在 $\beta<0$ 下 $E_+=\alpha+\sqrt2\beta$ 是久期方程的最小根。
Under $\beta<0$, $E_+=\alpha+\sqrt2\beta$ is the minimal root of the secular equation. -/
theorem chain3_ground_le_all_roots (P : HückelParameters) (hβ : P.beta < 0) (E : ℝ)
    (hE : SecularEquation (chain3 P) E) : Eplus P ≤ E := by
  rw [chain3_SecularEquation_iff] at hE
  have h := chain3_energy_order P hβ
  rcases hE with hE | hE | hE <;> subst hE
  · exact le_rfl
  · exact le_of_lt h.1
  · exact le_of_lt (lt_trans h.1 h.2)

/-- 当 $\beta\ne0$ 时三个根两两不同。When $\beta\ne0$ the three roots are pairwise distinct. -/
theorem chain3_energies_pairwise_distinct (P : HückelParameters) (hβ : P.beta ≠ 0) :
    Eplus P ≠ Ezero P ∧ Eplus P ≠ Eminus P ∧ Ezero P ≠ Eminus P := by
  have hs : Real.sqrt 2 * P.beta ≠ 0 := mul_ne_zero sqrt2_ne_zero hβ
  refine ⟨?_, ?_, ?_⟩
  · simp only [Eplus, Ezero]; intro h; exact hs (by linarith)
  · simp only [Eplus, Eminus]; intro h; exact hs (by linarith)
  · simp only [Ezero, Eminus]; intro h; exact hs (by linarith)

/-! ### LCAO eigenvectors / LCAO 本征向量 -/

/-- 邻接矩阵作用在 $\psi_+$ 上给出 $\sqrt2\,\psi_+$。
The adjacency matrix acts on $\psi_+$ as $\sqrt2\,\psi_+$. -/
theorem chain3Adjacency_mulVec_psiPlus :
    chain3Adjacency *ᵥ psiPlus = (Real.sqrt 2) • psiPlus := by
  funext i
  fin_cases i <;>
    simp [chain3Adjacency, psiPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring_nf <;> norm_num [sqrt2_pow_two]

/-- 邻接矩阵作用在 $\psi_0$ 上给出 $0$。The adjacency matrix acts on $\psi_0$ as $0$. -/
theorem chain3Adjacency_mulVec_psiZero :
    chain3Adjacency *ᵥ psiZero = (0:ℝ) • psiZero := by
  funext i
  fin_cases i <;>
    simp [chain3Adjacency, psiZero, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- 邻接矩阵作用在 $\psi_-$ 上给出 $-\sqrt2\,\psi_-$。
The adjacency matrix acts on $\psi_-$ as $-\sqrt2\,\psi_-$. -/
theorem chain3Adjacency_mulVec_psiMinus :
    chain3Adjacency *ᵥ psiMinus = (-(Real.sqrt 2)) • psiMinus := by
  funext i
  fin_cases i <;>
    simp [chain3Adjacency, psiMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring_nf <;> norm_num [sqrt2_pow_two]

/-- $\psi_+$ 满足 Hückel 本征方程 $H\psi_+=(\alpha+\sqrt2\beta)\psi_+$。
$\psi_+$ satisfies the Hückel eigenvalue equation $H\psi_+=(\alpha+\sqrt2\beta)\psi_+$. -/
theorem chain3_mulVec_psiPlus (P : HückelParameters) :
    chain3 P *ᵥ psiPlus = Eplus P • psiPlus := by
  show hückelMatrix P chain3Adjacency *ᵥ psiPlus = _
  rw [hückelMatrix_mulVec_eigen P chain3Adjacency psiPlus (Real.sqrt 2)
    chain3Adjacency_mulVec_psiPlus]
  simp only [Eplus]; congr 1; ring

/-- $\psi_0$ 满足 Hückel 本征方程 $H\psi_0=\alpha\psi_0$。
$\psi_0$ satisfies the Hückel eigenvalue equation $H\psi_0=\alpha\psi_0$. -/
theorem chain3_mulVec_psiZero (P : HückelParameters) :
    chain3 P *ᵥ psiZero = Ezero P • psiZero := by
  show hückelMatrix P chain3Adjacency *ᵥ psiZero = _
  rw [hückelMatrix_mulVec_eigen P chain3Adjacency psiZero 0 chain3Adjacency_mulVec_psiZero]
  simp [Ezero]

/-- $\psi_-$ 满足 Hückel 本征方程 $H\psi_-=(\alpha-\sqrt2\beta)\psi_-$。
$\psi_-$ satisfies the Hückel eigenvalue equation $H\psi_-=(\alpha-\sqrt2\beta)\psi_-$. -/
theorem chain3_mulVec_psiMinus (P : HückelParameters) :
    chain3 P *ᵥ psiMinus = Eminus P • psiMinus := by
  show hückelMatrix P chain3Adjacency *ᵥ psiMinus = _
  rw [hückelMatrix_mulVec_eigen P chain3Adjacency psiMinus (-(Real.sqrt 2))
    chain3Adjacency_mulVec_psiMinus]
  simp only [Eminus]; congr 1; ring

/-- $\psi_+$ 归一化。$\psi_+$ is normalized. -/
theorem psiPlus_normalized : ∑ i, psiPlus i * psiPlus i = 1 := by
  simp [psiPlus, Fin.sum_univ_three]
  field_simp
  norm_num [sqrt2_pow_two]

/-- $\psi_0$ 归一化。$\psi_0$ is normalized. -/
theorem psiZero_normalized : ∑ i, psiZero i * psiZero i = 1 := by
  simp [psiZero, Fin.sum_univ_three]
  field_simp
  norm_num [sqrt2_pow_two]

/-- $\psi_-$ 归一化。$\psi_-$ is normalized. -/
theorem psiMinus_normalized : ∑ i, psiMinus i * psiMinus i = 1 := by
  simp [psiMinus, Fin.sum_univ_three]
  field_simp
  norm_num [sqrt2_pow_two]

/-! ### Total π energy and Aufbau occupation / π 总能量与 Aufbau 占据 -/

/-- 烯丙基自由基的 π 总能量：$E_\pi=3\alpha+2\sqrt2\beta$。
The total π energy of the allyl radical: $E_\pi=3\alpha+2\sqrt2\beta$. -/
theorem allyl_totalPiEnergy (P : HückelParameters) :
    totalPiEnergy (orbitalEnergies P) occupationAllyl
      = 3 * P.alpha + 2 * Real.sqrt 2 * P.beta := by
  simp [totalPiEnergy, orbitalEnergies, occupationAllyl, Eplus, Ezero, Eminus,
    Fin.sum_univ_three]
  ring

/-- 在 $\beta<0$ 下，指定的占据数是 Aufbau 型的（能量单调）。
Under $\beta<0$ the specified occupation is of Aufbau type (monotone in energy). -/
theorem allyl_isAufbau (P : HückelParameters) (hβ : P.beta < 0) :
    IsAufbau (orbitalEnergies P) occupationAllyl := by
  have h := chain3_energy_order P hβ
  have hb : Real.sqrt 2 * P.beta < 0 := mul_neg_of_pos_of_neg sqrt2_pos hβ
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [orbitalEnergies, occupationAllyl, Eplus, Ezero, Eminus] at hij ⊢ <;> linarith

/-! ### Ethylene reference / 乙烯参考态 -/

/-- 乙烯久期行列式 $(\alpha-E)^2-\beta^2$。The ethylene secular determinant
$(\alpha-E)^2-\beta^2$. -/
theorem ethylene_secularDet (P : HückelParameters) (E : ℝ) :
    secularDet (ethylene P) E = (P.alpha - E)^2 - P.beta^2 := by
  rw [secularDet, secularMatrix, Matrix.det_fin_two]
  simp [overlapMatrix, ethylene, hückelMatrix, chain2Adjacency]
  ring

/-- 乙烯的两个 π 能量：$E=\alpha+\beta$ 与 $E=\alpha-\beta$。
The two ethylene π energies: $E=\alpha+\beta$ and $E=\alpha-\beta$. -/
theorem ethylene_SecularEquation_iff (P : HückelParameters) (E : ℝ) :
    SecularEquation (ethylene P) E ↔ E = P.alpha + P.beta ∨ E = P.alpha - P.beta := by
  rw [SecularEquation, ethylene_secularDet]
  have hfac : (P.alpha - E)^2 - P.beta^2
      = (P.alpha - E - P.beta) * (P.alpha - E + P.beta) := by ring
  constructor
  · intro h
    rw [hfac, mul_eq_zero] at h
    rcases h with h | h
    · right; linarith
    · left; linarith
  · rintro (h | h) <;> subst h <;> rw [hfac] <;> ring

/-- 在 $\beta<0$ 下乙烯的成键轨道低于反键轨道。
Under $\beta<0$ the ethylene bonding orbital lies below the antibonding orbital. -/
theorem ethylene_bonding_lt_antibonding (P : HückelParameters) (hβ : P.beta < 0) :
    P.alpha + P.beta < P.alpha - P.beta := by linarith

/-- 乙烯的归一化成键 LCAO 系数向量 $(1/\sqrt2,\ 1/\sqrt2)$。
The normalized ethylene bonding LCAO coefficient vector $(1/\sqrt2,\ 1/\sqrt2)$. -/
noncomputable def ethyleneBondingOrbital : Fin 2 → ℝ := fun _ => 1 / Real.sqrt 2

/-- 乙烯邻接矩阵作用在成键向量上给出 $1$。The ethylene adjacency matrix acts on the bonding
vector as $1$. -/
theorem chain2Adjacency_mulVec_bonding :
    chain2Adjacency *ᵥ ethyleneBondingOrbital = (1:ℝ) • ethyleneBondingOrbital := by
  funext i
  fin_cases i <;>
    simp [chain2Adjacency, ethyleneBondingOrbital, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]

/-- 乙烯成键轨道满足 $H\eta=(\alpha+\beta)\eta$。
The ethylene bonding orbital satisfies $H\eta=(\alpha+\beta)\eta$. -/
theorem ethylene_mulVec_bonding (P : HückelParameters) :
    ethylene P *ᵥ ethyleneBondingOrbital = (P.alpha + P.beta) • ethyleneBondingOrbital := by
  show hückelMatrix P chain2Adjacency *ᵥ ethyleneBondingOrbital = _
  rw [hückelMatrix_mulVec_eigen P chain2Adjacency ethyleneBondingOrbital 1
    chain2Adjacency_mulVec_bonding]
  simp

/-- 烯丙基自由基相对于乙烯型定域参考态的离域能
$(2\sqrt2-2)(-\beta)$。The allyl-radical delocalization energy relative to the ethylene-like
localized reference, $(2\sqrt2-2)(-\beta)$. -/
theorem allyl_delocalizationEnergy (P : HückelParameters) :
    delocalizationEnergy (allylLocalizedReference P)
        (totalPiEnergy (orbitalEnergies P) occupationAllyl)
      = (2 * Real.sqrt 2 - 2) * (-P.beta) := by
  rw [allyl_totalPiEnergy, delocalizationEnergy, allylLocalizedReference, ethylenePiEnergy]
  ring

/-- 在 $\beta<0$ 下离域能为正（共振稳定化）。
Under $\beta<0$ the delocalization energy is positive (resonance stabilization). -/
theorem allyl_delocalizationEnergy_pos (P : HückelParameters) (hβ : P.beta < 0) :
    0 < delocalizationEnergy (allylLocalizedReference P)
        (totalPiEnergy (orbitalEnergies P) occupationAllyl) := by
  rw [allyl_delocalizationEnergy]
  have h1 : 0 < 2 * Real.sqrt 2 - 2 := by nlinarith [one_lt_sqrt2]
  have h2 : 0 < -P.beta := by linarith
  exact mul_pos h1 h2

/-! ### π bond order / π 键级 -/

/-- 烯丙基自由基的 0–1 键级 $p_{01}=1/\sqrt2$。
The 0–1 bond order of the allyl radical, $p_{01}=1/\sqrt2$. -/
theorem allyl_bondOrder_01 :
    bondOrder moCoefficients occupationAllyl 0 1 = 1 / Real.sqrt 2 := by
  simp [bondOrder, moCoefficients, psiPlus, psiZero, psiMinus, occupationAllyl,
    Fin.sum_univ_three]

/-- 烯丙基自由基的 0–1 键级小于 1，体现离域。
The 0–1 bond order of the allyl radical is less than 1, exhibiting delocalization. -/
theorem allyl_bondOrder_01_lt_one :
    bondOrder moCoefficients occupationAllyl 0 1 < 1 := by
  rw [allyl_bondOrder_01, div_lt_one sqrt2_pos]
  exact one_lt_sqrt2

/-! ### Kernel `SpectralModel` instantiation / kernel `SpectralModel` 实例化 -/

/-- 三碳链谱阶梯的基态就是 $E_+$。The ground level of the three-carbon-chain ladder is $E_+$. -/
theorem chain3Spectrum_zero (P : HückelParameters) : chain3Spectrum P 0 = Eplus P := by
  simp [chain3Spectrum]

/-- 谱阶梯的基态不大于任何能级（$\beta<0$）。
The ground level of the ladder is no larger than any level ($\beta<0$). -/
theorem chain3Spectrum_ground_le (P : HückelParameters) (hβ : P.beta < 0) :
    ∀ n, chain3Spectrum P 0 ≤ chain3Spectrum P n := by
  have h := chain3_energy_order P hβ
  intro n
  by_cases h0 : n = 0
  · subst h0; simp [chain3Spectrum]
  by_cases h1 : n = 1
  · subst h1; simp [chain3Spectrum, h0]; exact le_of_lt h.1
  · simp [chain3Spectrum, h0, h1]; exact le_of_lt (lt_trans h.1 h.2)

/-- 把三碳链的离散谱实现为 kernel 的 `SpectralModel`（$\beta<0$ 时基态存在）。
Realizes the three-carbon-chain discrete spectrum as the kernel's `SpectralModel` (a ground state
exists for $\beta<0$). -/
noncomputable def chain3SpectralModel (P : HückelParameters) (hβ : P.beta < 0) : SpectralModel where
  energy := chain3Spectrum P
  ground_le := chain3Spectrum_ground_le P hβ

/-- 实例化后的基态能量等于 $E_+$。The instantiated ground-state energy equals $E_+$. -/
theorem chain3SpectralModel_ground (P : HückelParameters) (hβ : P.beta < 0) :
    (chain3SpectralModel P hβ).energy 0 = Eplus P := rfl

/-- 复用 kernel 的 `SpectralModel.ground_le_apply` 得到基态最小性。
Reusing the kernel's `SpectralModel.ground_le_apply` yields ground-state minimality. -/
theorem chain3SpectralModel_ground_le (P : HückelParameters) (hβ : P.beta < 0) (n : ℕ) :
    (chain3SpectralModel P hβ).energy 0 ≤ (chain3SpectralModel P hβ).energy n :=
  SpectralModel.ground_le_apply _ n

/-! ### Main theorem / 主定理 -/

/-- 三碳链 Hückel 理论主定理：在成键符号约定 $\beta<0$ 下，
(1) 久期方程的解恰为三个卡片给出的能量；(2) $E_+$ 是最小根；
(3) 烯丙基自由基 π 总能量为 $3\alpha+2\sqrt2\beta$；(4) 占据数是 Aufbau 型的；
(5) 相对于乙烯型定域键的离域能为正；(6) 0–1 π 键级为 $1/\sqrt2$ 且小于 1。
Main three-carbon-chain Hückel theorem: under the bonding sign convention $\beta<0$,
(1) the secular equation holds exactly for the card's three energies; (2) $E_+$ is the minimal
root; (3) the allyl-radical total π energy is $3\alpha+2\sqrt2\beta$; (4) the occupation is of
Aufbau type; (5) the delocalization energy relative to an ethylene-like localized bond is positive;
(6) the 0–1 π bond order is $1/\sqrt2$ and less than 1. -/
theorem chain3_hückel_summary (P : HückelParameters) (hβ : P.beta < 0) :
    (∀ E, SecularEquation (chain3 P) E ↔ E = Eplus P ∨ E = Ezero P ∨ E = Eminus P) ∧
    (∀ E, SecularEquation (chain3 P) E → Eplus P ≤ E) ∧
    totalPiEnergy (orbitalEnergies P) occupationAllyl
      = 3 * P.alpha + 2 * Real.sqrt 2 * P.beta ∧
    IsAufbau (orbitalEnergies P) occupationAllyl ∧
    0 < delocalizationEnergy (allylLocalizedReference P)
        (totalPiEnergy (orbitalEnergies P) occupationAllyl) ∧
    bondOrder moCoefficients occupationAllyl 0 1 = 1 / Real.sqrt 2 ∧
    bondOrder moCoefficients occupationAllyl 0 1 < 1 := by
  refine ⟨?_, chain3_ground_le_all_roots P hβ, allyl_totalPiEnergy P, allyl_isAufbau P hβ,
    allyl_delocalizationEnergy_pos P hβ, allyl_bondOrder_01, allyl_bondOrder_01_lt_one⟩
  intro E
  rw [chain3_SecularEquation_iff]
  simp only [Eplus, Ezero, Eminus]

end HMO
