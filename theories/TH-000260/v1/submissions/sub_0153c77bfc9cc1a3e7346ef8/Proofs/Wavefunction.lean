import Proofs.KernelIBP

/-!
# Wavefunction-level 1-RDM, 2-RDM and energy identities (TH-000260)

由波函数积分定义的 `gamma1`、`gamma2` 出发，证明：
1. γ₁ 的厄米对称性与对角密度恒等式（`gamma1 r r = electronDensity r`），电子密度逐点非负；
2. 归一化波函数的电子数迹恒等式 `∫ ρ(r) dr = N`；
3. 动能仅依赖 1-RDM：γ₁ 相同则动能相同；
4. 补充说明中的能量分解：固定核下电子能量与总能量由 γ₁ 和 γ₂ 共同确定（γ₁、γ₂ 相同则能量相同），
   且 `E_total = E_elec + V_nn = T + V_ne + V_ee + V_nn`。
-/

open MeasureTheory
open scoped InnerProductSpace Laplacian ComplexConjugate Topology

noncomputable section

namespace TRDM

section OneRDM

variable {n : ℕ}

lemma integral_conj_mul_self {ν : Measure (Fin n → Spatial)} {f : (Fin n → Spatial) → ℂ} :
    (∫ z, conj (f z) * f z ∂ν) = ((∫ z, Complex.normSq (f z) ∂ν : ℝ) : ℂ) := by
  calc (∫ z, conj (f z) * f z ∂ν)
      = ∫ z, ((Complex.normSq (f z) : ℝ) : ℂ) ∂ν := by
        apply integral_congr_ae
        filter_upwards with z
        rw [mul_comm, Complex.mul_conj]
    _ = ((∫ z, Complex.normSq (f z) ∂ν : ℝ) : ℂ) := integral_ofReal

/-- Hermitian symmetry of the spin-summed 1-RDM kernel (no integrability hypothesis needed). -/
theorem gamma1_hermitian (Ψ : (Fin (n + 1) → Spatial) → (Fin (n + 1) → Spin) → ℂ) (r r' : Spatial) :
    conj (gamma1 Ψ r r') = gamma1 Ψ r' r := by
  simp only [gamma1, map_mul, map_sum, map_natCast, ← integral_conj]
  apply congrArg (fun S : ℂ => ((n + 1 : ℕ) : ℂ) * S)
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro σ _
  apply integral_congr_ae
  filter_upwards with z
  simp only [Complex.conj_conj]
  ring

/-- The diagonal of `gamma1` is the real electron density cast to `ℂ` (card's `γ₁(r₁, r₁)` convention). -/
theorem gamma1_diagonal_eq_electronDensity
    (Ψ : (Fin (n + 1) → Spatial) → (Fin (n + 1) → Spin) → ℂ) (r : Spatial) :
    gamma1 Ψ r r = (electronDensity Ψ r : ℂ) := by
  unfold gamma1 electronDensity
  have hterm : ∀ (s : Spin) (σ : Fin n → Spin),
      (∫ z : (Fin n → Spatial),
        conj (Ψ (Fin.cons r z) (Fin.cons s σ)) * Ψ (Fin.cons r z) (Fin.cons s σ) ∂tailSpatialMeasure n)
      = ((∫ z : (Fin n → Spatial), Complex.normSq (Ψ (Fin.cons r z) (Fin.cons s σ))
          ∂tailSpatialMeasure n : ℝ) : ℂ) :=
    fun s σ => integral_conj_mul_self
  simp_rw [hterm]
  push_cast
  simp

lemma electronDensity_eq_re_gamma1_diag
    (Ψ : (Fin (n + 1) → Spatial) → (Fin (n + 1) → Spin) → ℂ) (r : Spatial) :
    electronDensity Ψ r = (gamma1 Ψ r r).re := by
  rw [gamma1_diagonal_eq_electronDensity, Complex.ofReal_re]

/-- Electron density is pointwise non-negative. -/
theorem electronDensity_nonneg
    (Ψ : (Fin (n + 1) → Spatial) → (Fin (n + 1) → Spin) → ℂ) (r : Spatial) :
    0 ≤ electronDensity Ψ r := by
  unfold electronDensity
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro s _
  apply Finset.sum_nonneg
  intro σ _
  exact integral_nonneg (fun z => Complex.normSq_nonneg _)

/-- Integrability of the electron density for a normalized wavefunction. -/
theorem integrable_electronDensity (W : ElectronWavefunction n) :
    Integrable (fun r => electronDensity W.amplitude r) (volume : Measure Spatial) := by
  have hInt := W.normalized.1
  have hsum : Integrable (fun r : Spatial => ∑ s : Spin, ∑ σ : Fin n → Spin,
      ∫ z : (Fin n → Spatial), Complex.normSq (W.amplitude (Fin.cons r z) (Fin.cons s σ))
        ∂tailSpatialMeasure n) (volume : Measure Spatial) :=
    integrable_finsetSum _ (fun s _ => integrable_finsetSum _ (fun σ _ => hInt s σ))
  have hmul := hsum.const_mul (((n + 1 : ℕ) : ℝ))
  exact hmul

/-- **Electron-number trace identity**: for a normalized wavefunction the integral of the
diagonal 1-RDM electron density equals `N = n + 1` (in atomic units, dimensionless electron count). -/
theorem integral_electronDensity_eq_electronNumber (W : ElectronWavefunction n) :
    (∫ r : Spatial, electronDensity W.amplitude r ∂(volume : Measure Spatial)) = ((n + 1 : ℕ) : ℝ) := by
  have hInt := W.normalized.1
  have hsum : Integrable (fun r : Spatial => ∑ s : Spin, ∑ σ : Fin n → Spin,
      ∫ z : (Fin n → Spatial), Complex.normSq (W.amplitude (Fin.cons r z) (Fin.cons s σ))
        ∂tailSpatialMeasure n) (volume : Measure Spatial) :=
    integrable_finsetSum _ (fun s _ => integrable_finsetSum _ (fun σ _ => hInt s σ))
  have heq : (∫ r : Spatial, electronDensity W.amplitude r ∂(volume : Measure Spatial)) =
      ((n + 1 : ℕ) : ℝ) * ∫ r : Spatial, ∑ s : Spin, ∑ σ : Fin n → Spin,
        ∫ z : (Fin n → Spatial), Complex.normSq (W.amplitude (Fin.cons r z) (Fin.cons s σ))
          ∂tailSpatialMeasure n ∂(volume : Measure Spatial) := by
    unfold electronDensity
    rw [integral_const_mul]
  rw [heq, W.normalized.2, mul_one]

/-- Electron-number trace also stated for the 1-RDM diagonal integral. -/
theorem integral_gamma1_diag_eq_electronNumber (W : ElectronWavefunction n) :
    (∫ r : Spatial, (oneRDM W r r).re ∂(volume : Measure Spatial)) = ((n + 1 : ℕ) : ℝ) := by
  have hfun : (fun r : Spatial => (oneRDM W r r).re) = fun r => electronDensity W.amplitude r := by
    funext r
    exact (electronDensity_eq_re_gamma1_diag W.amplitude r).symm
  rw [hfun]
  exact integral_electronDensity_eq_electronNumber W

/-- Wavefunction kinetic energy in the card's formula factors through `oneRDM W`. -/
theorem wavefunctionKineticEnergy_eq_from_oneRDM (W : ElectronWavefunction n) :
    wavefunctionKineticEnergy W = kineticEnergyFromRDM (oneRDM W) := rfl

/-- **Kinetic energy depends only on the 1-RDM**: two wavefunctions with the same 1-RDM kernel
have equal kinetic energy (no hypothesis on their 2-RDMs). -/
theorem wavefunctionKineticEnergy_congr_of_oneRDM_eq {n : ℕ} (W₁ W₂ : ElectronWavefunction n)
    (h1 : ∀ r r', oneRDM W₁ r r' = oneRDM W₂ r r') :
    wavefunctionKineticEnergy W₁ = wavefunctionKineticEnergy W₂ := by
  have hK : oneRDM W₁ = oneRDM W₂ := funext fun r => funext fun r' => h1 r r'
  unfold wavefunctionKineticEnergy
  rw [hK]

/-- Kernel version of the 1-RDM-only dependence of the kinetic functional. -/
theorem kineticEnergyFromRDM_congr {K₁ K₂ : Spatial → Spatial → ℂ}
    (hK : ∀ r r', K₁ r r' = K₂ r r') : kineticEnergyFromRDM K₁ = kineticEnergyFromRDM K₂ := by
  have h : K₁ = K₂ := funext fun r => funext fun r' => hK r r'
  rw [h]

/-- Wavefunction kinetic energy via the Laplacian–Dirichlet integration-by-parts theorem. -/
theorem wavefunctionKineticEnergy_eq_dirichletEnergy
    (W : ElectronWavefunction n) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial)
    (hK : Differentiable ℝ (Function.uncurry (oneRDM W)))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry (oneRDM W))))
    (hInt_diag1 : ∀ i, Integrable (fun x => partialDeriv1 (oneRDM W) (b i) x x) (volume : Measure Spatial))
    (hInt_lap : ∀ i, Integrable
      (fun x => (fderiv ℝ (fderiv ℝ (fun u => oneRDM W u x)) x (b i)) (b i)) (volume : Measure Spatial))
    (hInt_mix : ∀ i, Integrable
      (fun x => fderiv ℝ (fun y => partialDeriv1 (oneRDM W) (b i) x y) x (b i)) (volume : Measure Spatial)) :
    wavefunctionKineticEnergy W = dirichletEnergyFromRDM b (oneRDM W) :=
  kineticEnergyFromRDM_eq_dirichletEnergyFromRDM b (oneRDM W) hK hF hInt_diag1 hInt_lap hInt_mix

end OneRDM

section TwoRDM

variable {m : ℕ}

/-- Two-index exchange Hermitian symmetry of the spin-summed 2-RDM kernel. -/
theorem gamma2_hermitian (Ψ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ)
    (r1 r2 r1' r2' : Spatial) :
    conj (gamma2 Ψ r1 r2 r1' r2') = gamma2 Ψ r1' r2' r1 r2 := by
  simp only [gamma2, map_mul, map_sum, map_natCast, ← integral_conj]
  apply congrArg (fun S : ℂ => (((m + 2) * (m + 1) : ℕ) : ℂ) * S)
  apply Finset.sum_congr rfl
  intro s₁ _
  apply Finset.sum_congr rfl
  intro s₂ _
  apply Finset.sum_congr rfl
  intro σ _
  apply integral_congr_ae
  filter_upwards with z
  simp only [Complex.conj_conj]
  ring

/-- Diagonal of `gamma2` at `(r₁, r₂, r₁, r₂)` is the real pair density cast to `ℂ`. -/
theorem gamma2_diagonal_eq_pairDensity
    (Ψ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ) (r1 r2 : Spatial) :
    gamma2 Ψ r1 r2 r1 r2 = (pairDensity Ψ r1 r2 : ℂ) := by
  unfold gamma2 pairDensity
  have hterm : ∀ (s₁ s₂ : Spin) (σ : Fin m → Spin),
      (∫ z : (Fin m → Spatial),
        conj (Ψ (Fin.cons r1 (Fin.cons r2 z)) (Fin.cons s₁ (Fin.cons s₂ σ))) *
          Ψ (Fin.cons r1 (Fin.cons r2 z)) (Fin.cons s₁ (Fin.cons s₂ σ)) ∂tailSpatialMeasure m)
      = ((∫ z : (Fin m → Spatial),
          Complex.normSq (Ψ (Fin.cons r1 (Fin.cons r2 z)) (Fin.cons s₁ (Fin.cons s₂ σ)))
            ∂tailSpatialMeasure m : ℝ) : ℂ) :=
    fun s₁ s₂ σ => integral_conj_mul_self
  simp_rw [hterm]
  push_cast
  simp

lemma pairDensity_eq_re_gamma2_diag
    (Ψ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ) (r1 r2 : Spatial) :
    pairDensity Ψ r1 r2 = (gamma2 Ψ r1 r2 r1 r2).re := by
  rw [gamma2_diagonal_eq_pairDensity, Complex.ofReal_re]

/-- Pair density is pointwise non-negative. -/
theorem pairDensity_nonneg (Ψ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ)
    (r1 r2 : Spatial) : 0 ≤ pairDensity Ψ r1 r2 := by
  unfold pairDensity
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro s₁ _
  apply Finset.sum_nonneg
  intro s₂ _
  apply Finset.sum_nonneg
  intro σ _
  exact integral_nonneg (fun z => Complex.normSq_nonneg _)

/-- Card supplementary decomposition `E_elec = T + V_ne + V_ee` for `T = T[γ₁]` in kernel form. -/
theorem electronicEnergy_eq_T_add_Vne_add_Vee {A : Type*} [Fintype A] (Z : A → ℝ) (Rnuc : A → Spatial)
    {m : ℕ} (Ψ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ) :
    electronicEnergy Z Rnuc Ψ =
      kineticEnergyFromRDM (gamma1 (n := m + 1) Ψ) +
      ((nuclearElectronAttraction Z Rnuc (electronDensity (n := m + 1) Ψ) : ℝ) : ℂ) +
      ((electronElectronRepulsion (pairDensity (m := m) Ψ) : ℝ) : ℂ) := rfl

/-- Fixed-nuclei total energy `E_total = T + V_ne + V_ee + V_nn`. -/
theorem totalEnergy_eq_T_Vne_Vee_Vnn {A : Type*} [Fintype A] [LinearOrder A] (Z : A → ℝ)
    (Rnuc : A → Spatial) {m : ℕ} (Ψ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ) :
    totalEnergy Z Rnuc Ψ =
      kineticEnergyFromRDM (gamma1 (n := m + 1) Ψ) +
      ((nuclearElectronAttraction Z Rnuc (electronDensity (n := m + 1) Ψ) : ℝ) : ℂ) +
      ((electronElectronRepulsion (pairDensity (m := m) Ψ) : ℝ) : ℂ) +
      ((nuclearNuclearRepulsion Z Rnuc : ℝ) : ℂ) := by
  unfold totalEnergy electronicEnergy
  ring

lemma electronDensity_eq_of_gamma1_eq {n : ℕ}
    {Ψ₁ Ψ₂ : (Fin (n + 1) → Spatial) → (Fin (n + 1) → Spin) → ℂ}
    (h1 : gamma1 Ψ₁ = gamma1 Ψ₂) : electronDensity Ψ₁ = electronDensity Ψ₂ := by
  funext r
  rw [electronDensity_eq_re_gamma1_diag Ψ₁, electronDensity_eq_re_gamma1_diag Ψ₂, h1]

lemma pairDensity_eq_of_gamma2_eq {m : ℕ}
    {Ψ₁ Ψ₂ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ}
    (h2 : gamma2 Ψ₁ = gamma2 Ψ₂) : pairDensity Ψ₁ = pairDensity Ψ₂ := by
  funext r1
  funext r2
  rw [pairDensity_eq_re_gamma2_diag Ψ₁, pairDensity_eq_re_gamma2_diag Ψ₂, h2]

/-- **Electronic energy is determined by the 1-RDM and the 2-RDM** (card's concluding statement):
two wavefunctions with equal `gamma1` and equal `gamma2` kernels have equal `E_elec` at fixed nuclei. -/
theorem electronicEnergy_congr_of_rdm_eq {A : Type*} [Fintype A] (Z : A → ℝ) (Rnuc : A → Spatial)
    {m : ℕ} {Ψ₁ Ψ₂ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ}
    (h1 : gamma1 (n := m + 1) Ψ₁ = gamma1 (n := m + 1) Ψ₂)
    (h2 : gamma2 (m := m) Ψ₁ = gamma2 (m := m) Ψ₂) :
    electronicEnergy Z Rnuc Ψ₁ = electronicEnergy Z Rnuc Ψ₂ := by
  have hρ : electronDensity (n := m + 1) Ψ₁ = electronDensity (n := m + 1) Ψ₂ :=
    electronDensity_eq_of_gamma1_eq h1
  have hpd : pairDensity (m := m) Ψ₁ = pairDensity (m := m) Ψ₂ :=
    pairDensity_eq_of_gamma2_eq h2
  unfold electronicEnergy
  rw [h1, hρ, hpd]

/-- Fixed-nuclei total energy is determined by the 1-RDM and 2-RDM (for fixed nuclei positions/charges). -/
theorem totalEnergy_congr_of_rdm_eq {A : Type*} [Fintype A] [LinearOrder A] (Z : A → ℝ)
    (Rnuc : A → Spatial) {m : ℕ} {Ψ₁ Ψ₂ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ}
    (h1 : gamma1 (n := m + 1) Ψ₁ = gamma1 (n := m + 1) Ψ₂)
    (h2 : gamma2 (m := m) Ψ₁ = gamma2 (m := m) Ψ₂) :
    totalEnergy Z Rnuc Ψ₁ = totalEnergy Z Rnuc Ψ₂ := by
  unfold totalEnergy
  rw [electronicEnergy_congr_of_rdm_eq Z Rnuc h1 h2]

/-- 1-RDM-only congruence for `E_elec` when the 2-RDM is fixed is subsumed above; for `V_ne` alone
the 1-RDM suffices: equal `gamma1` implies equal nuclear-electron attraction. -/
theorem nuclearElectronAttraction_congr_of_gamma1_eq {A : Type*} [Fintype A] (Z : A → ℝ)
    (Rnuc : A → Spatial) {n : ℕ} {Ψ₁ Ψ₂ : (Fin (n + 1) → Spatial) → (Fin (n + 1) → Spin) → ℂ}
    (h1 : gamma1 Ψ₁ = gamma1 Ψ₂) :
    nuclearElectronAttraction Z Rnuc (electronDensity Ψ₁) =
      nuclearElectronAttraction Z Rnuc (electronDensity Ψ₂) := by
  rw [electronDensity_eq_of_gamma1_eq h1]

/-- 1-RDM-only dependence of the wavefunction kinetic energy stated via `oneRDM` equality. -/
theorem wavefunctionKineticEnergy_congr_of_oneRDM_kernel_eq {n : ℕ} (W₁ W₂ : ElectronWavefunction n)
    (h1 : oneRDM W₁ = oneRDM W₂) : wavefunctionKineticEnergy W₁ = wavefunctionKineticEnergy W₂ :=
  wavefunctionKineticEnergy_congr_of_oneRDM_eq W₁ W₂ (fun r r' => congrFun (congrFun h1 r) r')

end TwoRDM

end TRDM
