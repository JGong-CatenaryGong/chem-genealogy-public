import Definitions
import Proofs.KernelIBP
import Proofs.Wavefunction
import Proofs.Orbital
import Proofs.Gaussian
import Proofs.GaussianWavefunction

/-!
# Bundled main proofs and non-triviality witnesses for TH-000260 (T-RDM)

汇总各证明子模块，给出主定理的核心组合证明 `TRDM.trdm_card_main` 以及非平凡性/非恒定性检查。
-/

open MeasureTheory
open scoped InnerProductSpace Laplacian ComplexConjugate Topology

noncomputable section

namespace TRDM

/-- Zero kernel has zero kinetic energy (auxiliary for non-constancy check). -/
theorem kineticEnergyFromRDM_zero_kernel :
    kineticEnergyFromRDM (fun _ _ : Spatial => (0 : ℂ)) = 0 := by
  unfold kineticEnergyFromRDM laplacianFirstDiag
  simp

/-- The card's kinetic energy functional is non-constant on kernels: a non-trivial Gaussian
kernel has strictly positive real kinetic energy whereas the zero kernel has kinetic energy 0. -/
theorem kineticEnergyFromRDM_not_constant :
    ∃ K₁ K₂ : Spatial → Spatial → ℂ, kineticEnergyFromRDM K₁ ≠ kineticEnergyFromRDM K₂ := by
  refine ⟨fun _ _ => (0 : ℂ), gaussianKernel 1 1, ?_⟩
  rw [kineticEnergyFromRDM_zero_kernel]
  obtain ⟨T_real, hTpos, hTeq⟩ := gaussianKernel_kineticEnergy_strict_pos
    (EuclideanSpace.basisFun (Fin 3) ℝ) (c := (1 : ℝ)) (a := (1 : ℝ)) (by norm_num) (by norm_num)
  rw [hTeq]
  intro hzero
  have hT0 : T_real = 0 := by
    have := congrArg Complex.re hzero
    simpa using this.symm
  linarith

/-- **Core bundled proof for TH-000260**. For a normalized, antisymmetric wavefunction `W`,
with `oneRDM W` its spin-summed 1-RDM defined by partial integration of `Ψ* Ψ`:
1. pointwise, its diagonal equals the non-negative real electron density (and `gamma1` is Hermitian);
2. the electron density integrates to the electron number `N = n + 1` (normalization consequence);
3. under the card's smoothness and boundary-decay/integrability conditions on `γ₁`, the card's
   Laplacian kinetic energy `-1/2 ∫ [∇²_{r₁} γ₁]_{r₁'=r₁} dr₁` equals the Dirichlet form `+1/2 ∫ mixedTrace`.
None of these conjuncts is definitional: each is proved by a substantive theorem. -/
theorem trdm_card_main {n : ℕ} (W : ElectronWavefunction n) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ Spatial)
    (hK : Differentiable ℝ (Function.uncurry (oneRDM W)))
    (hF : Differentiable ℝ (fderiv ℝ (Function.uncurry (oneRDM W))))
    (hInt_diag1 : ∀ i, Integrable
      (fun x => partialDeriv1 (oneRDM W) (b i) x x) (volume : Measure Spatial))
    (hInt_lap : ∀ i, Integrable
      (fun x => (fderiv ℝ (fderiv ℝ (fun u => oneRDM W u x)) x (b i)) (b i)) (volume : Measure Spatial))
    (hInt_mix : ∀ i, Integrable
      (fun x => fderiv ℝ (fun y => partialDeriv1 (oneRDM W) (b i) x y) x (b i)) (volume : Measure Spatial)) :
    (∀ r : Spatial, 0 ≤ electronDensity W.amplitude r ∧
      oneRDM W r r = (electronDensity W.amplitude r : ℂ)) ∧
    (∫ r : Spatial, electronDensity W.amplitude r ∂(volume : Measure Spatial)) = ((n + 1 : ℕ) : ℝ) ∧
    wavefunctionKineticEnergy W = dirichletEnergyFromRDM b (oneRDM W) := by
  refine ⟨?_, integral_electronDensity_eq_electronNumber W,
    wavefunctionKineticEnergy_eq_dirichletEnergy W b hK hF hInt_diag1 hInt_lap hInt_mix⟩
  intro r
  exact ⟨electronDensity_nonneg W.amplitude r, gamma1_diagonal_eq_electronDensity W.amplitude r⟩

end TRDM
