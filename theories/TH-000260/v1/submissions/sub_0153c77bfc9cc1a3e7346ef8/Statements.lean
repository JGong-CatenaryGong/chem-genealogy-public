import Proofs

/-!
# Card-level main statements for TH-000260: 由一阶约化密度矩阵给出的动能

本文件给出面向理论卡的导出主定理接口，全部证明来自 `Proofs` 中的实质分析推导。
主定理 `TRDM.kineticEnergyFrom1RDM_main` 不是定义展开，而是三个非平凡结果的合取：
(1) γ₁ 对角为逐点非负的实电子密度（且波函数归一、反对称前提由 `W` 显式承载）；
(2) 电子密度全空间积分等于电子数 `N = n + 1`；
(3) 在卡片声明的光滑性与无穷远衰减/可积条件下，卡片动能公式
`T = -1/2 ∫ [∇²_{r₁} γ₁(r₁, r₁')]_{r₁' = r₁} dr₁` 通过分部积分等于非负 Dirichlet 形式 `+1/2 ∫ mixedTrace`。

This file states the exported Theory Card main interface proved by substantive results in `Proofs`.
The primary theorem `TRDM.kineticEnergyFrom1RDM_main` is a non-definitional conjunction combining
the diagonal electron-density identity and non-negativity, electron-number trace from normalization,
and the Laplacian-to-Dirichlet integration-by-parts equality for the card's kinetic energy.
-/

open MeasureTheory
open scoped InnerProductSpace Laplacian ComplexConjugate Topology

noncomputable section

namespace TRDM

/-- **Primary Theory Card theorem (TH-000260, T-RDM)**.

设 `W` 为归一化、反对称的 `N = n + 1` 电子波函数（自旋求和在 `gamma1` 中显式对角求和），
`oneRDM W` 为按 `N ∫ Ψ* Ψ` 定义的 1-RDM。在其足够可微、相关对角导数与二阶导数项全空间可积
（即分部积分边界项为零、积分有定义）的条件下：
1. 对任意 `r`，`γ₁(r, r) = ρ(r)` 且电子密度 `ρ(r) ≥ 0`；
2. `∫ ρ(r) dr = N`（电子数归一化）；
3. 精确动能 `T = -1/2 ∫ [∇²_{r₁} γ₁(r₁, r₁')]_{r₁'=r₁} dr₁` 等于 `+1/2 ∫ mixedTrace γ₁ dr`（Dirichlet 形式）。

Let `W` be a normalized, antisymmetric `N = n + 1` electron wavefunction and `oneRDM W` its
spin-summed 1-RDM kernel defined by the partial integral of `conj Ψ * Ψ`. Under the card's
sufficient differentiability and decay/integrability conditions making the integral and boundary
terms well defined: (i) the diagonal of `γ₁` is the non-negative electron density; (ii) the density
integrates to the electron number `N`; and (iii) the exact kinetic energy `T` equals the Dirichlet
mixed-gradient trace form by whole-space integration by parts (vanishing boundary flux).
Kinetic energy is a functional solely of `oneRDM W` (see `wavefunctionKineticEnergy_congr_of_oneRDM_eq`). -/
theorem kineticEnergyFrom1RDM_main {n : ℕ} (W : ElectronWavefunction n) {ι : Type*} [Fintype ι]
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
    wavefunctionKineticEnergy W = dirichletEnergyFromRDM b (oneRDM W) :=
  trdm_card_main W b hK hF hInt_diag1 hInt_lap hInt_mix

/-- Card statement `γ₁(r₁, r₁') = N ∫ Ψ*(r₁', z) Ψ(r₁, z)` combined with normalization,
explicitly exposed as a theorem wrapper of `gamma1` (`oneRDM`) for statement mapping. -/
theorem oneRDM_def_card_form {n : ℕ} (W : ElectronWavefunction n) (r r' : Spatial) :
    oneRDM W r r' =
      ((n + 1 : ℕ) : ℂ) * ∑ s : Spin, ∑ σ : Fin n → Spin,
        (∫ z : (Fin n → Spatial),
          conj (W.amplitude (Fin.cons r' z) (Fin.cons s σ)) *
            W.amplitude (Fin.cons r z) (Fin.cons s σ) ∂tailSpatialMeasure n) := rfl

end TRDM
