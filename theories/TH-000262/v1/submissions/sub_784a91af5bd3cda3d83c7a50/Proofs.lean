import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Proofs for the electron-electron repulsion energy (TH-000262)

The substantive steps are:

* `vee_spin` — exchange of the finite spin sum with the six-dimensional
  Coulomb integral, realizing the card's implicit spin summation;
* `vee_nonneg` and `vee_spin_nonneg` — nonnegativity of the repulsion energy
  for nonnegative pair densities;
* `vee_eq_of_same_pairdensity` — the energy depends only on the pair density
  diagonal of the 2-RDM;
* `vee_smul`, `vee_add` — linearity of the energy in the pair kernel;
* `vee_eq_coulomb_add_exchange` and `coulombPart_eq_of_same_diagonal` — the
  Coulomb / exchange-correlation split and the fact that the Coulomb part
  depends only on the 1-RDM diagonal;
* `vee_spin_background` — the pair density of a spin-summed kernel is the sum
  of the spin-resolved pair densities.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace VEE

/-! ## Finite-sum integration helpers -/

/-- Integrability of a finite pointwise sum of integrable real functions. -/
lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : Integrable (f a) μ := hf a (by simp)
      have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
        ih (fun i hi => hf i (by simp [hi]))
      have := hfa.add hfs
      convert this using 1
      ext x
      simp [Finset.sum_insert ha]

/-- Interchange of a finite sum and the Bochner integral for integrable real
functions. -/
lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfa : Integrable (f a) μ := hf a (by simp)
      have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
        integrable_sum_finset s f (fun i hi => hf i (by simp [hi]))
      have ih' : ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
        ih (fun i hi => hf i (by simp [hi]))
      calc
        ∫ x, (∑ i ∈ insert a s, f i x) ∂μ
            = ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ := by
                simp [Finset.sum_insert ha]
        _ = ∫ x, f a x ∂μ + ∫ x, (∑ i ∈ s, f i x) ∂μ := by
                exact integral_add hfa hfs
        _ = (∫ x, f a x ∂μ) + ∑ i ∈ s, ∫ x, f i x ∂μ := by rw [ih']
        _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by
                simp [Finset.sum_insert ha]

/-- Fintype version of finite-sum integration. -/
lemma integral_fintype_sum {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} (f : ι → α → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    ∫ x, (∑ i, f i x) ∂μ = ∑ i, ∫ x, f i x ∂μ := by
  simpa using integral_sum_finset (Finset.univ : Finset ι) f (fun i _ => hf i)

/-! ## Spin summation -/

/-- The spin-summed electron-electron repulsion energy equals one half of the
sum over spins of the individual spin-resolved Coulomb integrals.  This is the
formal content of the card's implicit spin summation and its factor `1/2`. -/
theorem vee_spin {Γ : Type*} [Fintype Γ] (γ2 : Γ → PairKernel)
    (hI : ∀ σ, Integrable (pairInteraction (γ2 σ)) (volume.prod volume)) :
    electronRepulsionEnergy (spinSummedPairKernel γ2) =
      (1 / 2 : ℝ) *
        ∑ σ : Γ, ∫ z, pairInteraction (γ2 σ) z ∂(volume.prod volume) := by
  unfold electronRepulsionEnergy
  have hpoint : ∀ z : Space × Space,
      pairInteraction (spinSummedPairKernel γ2) z =
        ∑ σ : Γ, pairInteraction (γ2 σ) z := by
    intro z
    unfold pairInteraction spinSummedPairKernel
    rw [Complex.re_sum, Finset.sum_mul]
  have hInt :
      ∫ z, pairInteraction (spinSummedPairKernel γ2) z ∂(volume.prod volume) =
        ∑ σ : Γ, ∫ z, pairInteraction (γ2 σ) z ∂(volume.prod volume) := by
    have hfun : pairInteraction (spinSummedPairKernel γ2) =
        fun z => ∑ σ : Γ, pairInteraction (γ2 σ) z := by
      funext z
      exact hpoint z
    rw [hfun]
    exact integral_fintype_sum (fun σ z => pairInteraction (γ2 σ) z) hI
  rw [hInt]

/-- The spin-summed pair density is the sum of the spin-resolved pair
densities. -/
theorem vee_pairDensity_spin {Γ : Type*} [Fintype Γ] (γ2 : Γ → PairKernel)
    (x y : Space) :
    pairDensity (spinSummedPairKernel γ2) x y =
      ∑ σ : Γ, pairDensity (γ2 σ) x y := by
  unfold pairDensity spinSummedPairKernel
  rw [Complex.re_sum]

/-! ## Nonnegativity -/

/-- If the pair density diagonal is pointwise nonnegative, the electron-electron
repulsion energy is nonnegative. -/
theorem vee_nonneg (γ2 : PairKernel)
    (h : ∀ x y : Space, 0 ≤ (γ2 x y x y).re) :
    0 ≤ electronRepulsionEnergy γ2 := by
  unfold electronRepulsionEnergy
  refine mul_nonneg (by norm_num) ?_
  refine integral_nonneg fun z => ?_
  exact mul_nonneg (h z.1 z.2) (pairCoulombKernel_nonneg z.1 z.2)

/-- Nonnegativity for a spin-summed pair kernel: it suffices that every
spin-resolved pair density be pointwise nonnegative. -/
theorem vee_spin_nonneg {Γ : Type*} [Fintype Γ] (γ2 : Γ → PairKernel)
    (hρ : ∀ (σ : Γ) (x y : Space), 0 ≤ (γ2 σ x y x y).re) :
    0 ≤ electronRepulsionEnergy (spinSummedPairKernel γ2) := by
  refine vee_nonneg (spinSummedPairKernel γ2) ?_
  intro x y
  unfold spinSummedPairKernel
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun σ _ => hρ σ x y

/-! ## Dependence on the pair density diagonal of the 2-RDM -/

/-- If two pair kernels have the same real diagonal, then they give the same
electron-electron repulsion energy. -/
theorem vee_eq_of_same_pairdensity (γ2 γ2' : PairKernel)
    (h : ∀ x y : Space, (γ2' x y x y).re = (γ2 x y x y).re) :
    electronRepulsionEnergy γ2' = electronRepulsionEnergy γ2 := by
  have hfun : pairInteraction γ2' = pairInteraction γ2 := by
    funext z
    unfold pairInteraction
    rw [h z.1 z.2]
  unfold electronRepulsionEnergy
  rw [hfun]

/-! ## Linearity in the pair kernel -/

/-- Homogeneity of the electron-electron repulsion energy in the pair kernel. -/
theorem vee_smul (c : ℝ) (γ2 : PairKernel) :
    electronRepulsionEnergy (pairKernelScale c γ2) =
      c * electronRepulsionEnergy γ2 := by
  unfold electronRepulsionEnergy
  have hpoint : ∀ z : Space × Space,
      pairInteraction (pairKernelScale c γ2) z = c * pairInteraction γ2 z := by
    intro z
    unfold pairInteraction pairKernelScale
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hfun : pairInteraction (pairKernelScale c γ2) =
      fun z => c * pairInteraction γ2 z := by
    funext z
    exact hpoint z
  rw [hfun, integral_const_mul]
  ring

/-- Additivity of the electron-electron repulsion energy in the pair kernel,
assuming both weighted pair integrands are integrable. -/
theorem vee_add (γ2 γ2' : PairKernel)
    (hI : Integrable (pairInteraction γ2) (volume.prod volume))
    (hI' : Integrable (pairInteraction γ2') (volume.prod volume)) :
    electronRepulsionEnergy (pairKernelAdd γ2 γ2') =
      electronRepulsionEnergy γ2 + electronRepulsionEnergy γ2' := by
  unfold electronRepulsionEnergy
  have hpoint : ∀ z : Space × Space,
      pairInteraction (pairKernelAdd γ2 γ2') z =
        pairInteraction γ2 z + pairInteraction γ2' z := by
    intro z
    unfold pairInteraction pairKernelAdd
    rw [Complex.add_re]
    ring
  have hfun : pairInteraction (pairKernelAdd γ2 γ2') =
      fun z => pairInteraction γ2 z + pairInteraction γ2' z := by
    funext z
    exact hpoint z
  rw [hfun, integral_add hI hI']
  ring

/-! ## Coulomb / exchange-correlation split -/

/-- The exact repulsion energy splits into a Coulomb part depending only on the
1-RDM diagonal and an exchange-correlation part carried by the pair kernel:
$V_{ee}=J[\gamma_1]+(V_{ee}-J[\gamma_1])$. -/
theorem vee_eq_coulomb_add_exchange (γ1 : Kernel) (γ2 : PairKernel) :
    electronRepulsionEnergy γ2 =
      coulombPart γ1 + exchangeCorrelationPart γ1 γ2 := by
  unfold exchangeCorrelationPart
  ring

/-- The Coulomb part depends only on the diagonal of the 1-RDM kernel. -/
theorem coulombPart_eq_of_same_diagonal (γ1 γ1' : Kernel)
    (h : ∀ x : Space, (γ1' x x).re = (γ1 x x).re) :
    coulombPart γ1' = coulombPart γ1 := by
  have hfun : (fun z : Space × Space =>
      (γ1' z.1 z.1).re * (γ1' z.2 z.2).re * pairCoulombKernel z.1 z.2) =
      fun z => (γ1 z.1 z.1).re * (γ1 z.2 z.2).re *
        pairCoulombKernel z.1 z.2 := by
    funext z
    rw [h z.1, h z.2]
  unfold coulombPart coulombFunctional oneBodyDensity
  rw [hfun]

/-- The exchange-correlation part depends only on the 1-RDM diagonal and the
pair density diagonal. -/
theorem exchangeCorrelationPart_eq_of_same_diagonals (γ1 γ1' : Kernel)
    (γ2 γ2' : PairKernel)
    (h1 : ∀ x : Space, (γ1' x x).re = (γ1 x x).re)
    (h2 : ∀ x y : Space, (γ2' x y x y).re = (γ2 x y x y).re) :
    exchangeCorrelationPart γ1' γ2' = exchangeCorrelationPart γ1 γ2 := by
  unfold exchangeCorrelationPart
  rw [vee_eq_of_same_pairdensity γ2 γ2' h2,
    coulombPart_eq_of_same_diagonal γ1 γ1' h1]

/-! ## Supplementary total-energy remark -/

/-- Electronic energy is the sum of the kinetic, electron-nuclear and
electron-electron terms. -/
theorem electronicEnergy_eq_components
    {ι : Type*} [Fintype ι] (nuclei : ι → Nucleus)
    (γ1 : Kernel) (γ2 : PairKernel) (kineticDiagonal : Density) :
    electronicEnergy nuclei γ1 γ2 kineticDiagonal =
      kineticEnergy kineticDiagonal + vneOfKernel nuclei γ1 +
        electronRepulsionEnergy γ2 := rfl

/-- The fixed-nucleus total energy is the electronic energy plus the
nuclear-nuclear repulsion. -/
theorem totalEnergy_eq_components
    {ι : Type*} [Fintype ι] [LinearOrder ι] (nuclei : ι → Nucleus)
    (γ1 : Kernel) (γ2 : PairKernel) (kineticDiagonal : Density) :
    totalEnergy nuclei γ1 γ2 kineticDiagonal =
      kineticEnergy kineticDiagonal + vneOfKernel nuclei γ1 +
        electronRepulsionEnergy γ2 + nuclearRepulsionEnergy nuclei := rfl

/-- The repulsion energy of the zero pair kernel is zero. -/
theorem vee_zero :
    electronRepulsionEnergy (fun _ _ _ _ => (0 : ℂ)) = 0 := by
  unfold electronRepulsionEnergy pairInteraction
  simp

end VEE
