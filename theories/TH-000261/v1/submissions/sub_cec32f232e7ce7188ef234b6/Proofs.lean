import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Proofs for the electron-nuclear attraction energy (TH-000261)

The substantive steps are:

* `vne_spin` — exchange of the finite spin sum with the Coulomb integral;
* `vne_spin_nonpos` — sign of the attraction energy for nonnegative charges
  and densities;
* `vne_add`, `vne_smul` — additivity and homogeneity in the density;
* `vne_eq_of_same_diagonal` — the functional depends only on the diagonal of
  the 1-RDM;
* `slater_vne_eq_orbital_sum` — the single-determinant reduction to the sum
  of occupied-orbital Coulomb integrals, which is the relation to the
  1-RDM theory of a single Slater determinant.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace VNE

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

/-! ## Basic complex identity -/

/-- The real part of `star z * z` is the squared norm. -/
lemma star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  have h : star z * z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [h, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-! ## Spin summation -/

/-- The spin-summed electron-nuclear attraction energy equals the sum over
spins of the individual spin-resolved Coulomb integrals.  This is the formal
content of the card's implicit spin summation. -/
theorem vne_spin
    {ι Γ : Type*} [Fintype ι] [Fintype Γ]
    (nuclei : ι → Nucleus) (γ : Γ → Kernel)
    (hI : ∀ a σ, Integrable
      (fun x : Space => (γ σ x x).re * coulombKernel (nuclei a).position x)
      volume) :
    vneOfKernel nuclei (spinSummedKernel γ) =
      -∑ a, (nuclei a).charge *
        ∑ σ, ∫ x, (γ σ x x).re * coulombKernel (nuclei a).position x := by
  unfold vneOfKernel vne spinSummedKernel
  have hpoint : ∀ (a : ι) (x : Space),
      (∑ σ : Γ, γ σ x x).re * coulombKernel (nuclei a).position x =
        ∑ σ : Γ, ((γ σ x x).re * coulombKernel (nuclei a).position x) := by
    intro a x
    rw [Complex.re_sum, Finset.sum_mul]
  have hInt : ∀ a : ι,
      ∫ x, (∑ σ : Γ, γ σ x x).re * coulombKernel (nuclei a).position x =
        ∑ σ : Γ, ∫ x, (γ σ x x).re * coulombKernel (nuclei a).position x := by
    intro a
    have hfun : (fun x : Space =>
        (∑ σ : Γ, γ σ x x).re * coulombKernel (nuclei a).position x) =
        fun x : Space =>
          ∑ σ : Γ, ((γ σ x x).re * coulombKernel (nuclei a).position x) := by
      funext x
      exact hpoint a x
    rw [hfun]
    exact integral_fintype_sum
      (fun (σ : Γ) (x : Space) => (γ σ x x).re * coulombKernel (nuclei a).position x)
      (fun σ => hI a σ)
  simp_rw [hInt]

/-- Nonpositivity of the electron-nuclear attraction energy for nonnegative
nuclear charges and a nonnegative spin-summed density. -/
theorem vne_spin_nonpos
    {ι Γ : Type*} [Fintype ι] [Fintype Γ]
    (nuclei : ι → Nucleus) (γ : Γ → Kernel)
    (hZ : ∀ a, 0 ≤ (nuclei a).charge)
    (hρ : ∀ σ x, 0 ≤ (γ σ x x).re)
    (hI : ∀ a σ, Integrable
      (fun x : Space => (γ σ x x).re * coulombKernel (nuclei a).position x)
      volume) :
    vneOfKernel nuclei (spinSummedKernel γ) ≤ 0 := by
  rw [vne_spin nuclei γ hI]
  have hIntNonneg : ∀ a σ, 0 ≤
      ∫ x, (γ σ x x).re * coulombKernel (nuclei a).position x := by
    intro a σ
    exact integral_nonneg
      (fun x => mul_nonneg (hρ σ x) (coulombKernel_nonneg _ _))
  have hSpinSum : ∀ a, 0 ≤
      ∑ σ : Γ, ∫ x, (γ σ x x).re * coulombKernel (nuclei a).position x :=
    fun a => Finset.sum_nonneg (fun σ _ => hIntNonneg a σ)
  have hTerm : ∀ a, 0 ≤
      (nuclei a).charge *
        ∑ σ : Γ, ∫ x, (γ σ x x).re * coulombKernel (nuclei a).position x :=
    fun a => mul_nonneg (hZ a) (hSpinSum a)
  have hSum : 0 ≤ ∑ a : ι, (nuclei a).charge *
      ∑ σ : Γ, ∫ x, (γ σ x x).re * coulombKernel (nuclei a).position x :=
    Finset.sum_nonneg (fun a _ => hTerm a)
  simpa using neg_nonpos.mpr hSum

/-! ## Dependence on the diagonal of the 1-RDM -/

/-- If two spin-resolved families of 1-RDM kernels have the same real diagonal,
then they give the same electron-nuclear attraction energy. -/
theorem vne_eq_of_same_diagonal
    {ι Γ : Type*} [Fintype ι] [Fintype Γ]
    (nuclei : ι → Nucleus) (γ γ' : Γ → Kernel)
    (h : ∀ σ x, (γ' σ x x).re = (γ σ x x).re) :
    vneOfKernel nuclei (spinSummedKernel γ') =
      vneOfKernel nuclei (spinSummedKernel γ) := by
  have hdiag : ∀ x : Space,
      (spinSummedKernel γ' x x).re = (spinSummedKernel γ x x).re := by
    intro x
    unfold spinSummedKernel
    rw [Complex.re_sum, Complex.re_sum]
    exact Finset.sum_congr rfl (fun σ _ => h σ x)
  unfold vneOfKernel vne
  simp_rw [hdiag]

/-! ## Linearity in the electron density -/

/-- Homogeneity of the electron-nuclear attraction energy in the density. -/
theorem vne_smul
    {ι : Type*} [Fintype ι]
    (nuclei : ι → Nucleus) (c : ℝ) (ρ : Density) :
    vne nuclei (fun x => c * ρ x) = c * vne nuclei ρ := by
  unfold vne
  have hInt : ∀ a : ι,
      ∫ x, (c * ρ x) * coulombKernel (nuclei a).position x =
        c * ∫ x, ρ x * coulombKernel (nuclei a).position x := by
    intro a
    have hfun : (fun x : Space => (c * ρ x) * coulombKernel (nuclei a).position x) =
        fun x : Space => c * (ρ x * coulombKernel (nuclei a).position x) := by
      funext x
      ring
    rw [hfun, integral_const_mul]
  simp_rw [hInt]
  have hsum : ∑ a : ι, (nuclei a).charge *
      (c * ∫ x, ρ x * coulombKernel (nuclei a).position x) =
      c * ∑ a : ι, (nuclei a).charge *
        ∫ x, ρ x * coulombKernel (nuclei a).position x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hsum]
  ring

/-- Additivity of the electron-nuclear attraction energy in the density,
assuming each nucleus-density Coulomb integral is integrable. -/
theorem vne_add
    {ι : Type*} [Fintype ι]
    (nuclei : ι → Nucleus) (ρ ρ' : Density)
    (hρ : ∀ a, Integrable
      (fun x : Space => ρ x * coulombKernel (nuclei a).position x) volume)
    (hρ' : ∀ a, Integrable
      (fun x : Space => ρ' x * coulombKernel (nuclei a).position x) volume) :
    vne nuclei (fun x => ρ x + ρ' x) = vne nuclei ρ + vne nuclei ρ' := by
  unfold vne
  have hInt : ∀ a : ι,
      ∫ x, (ρ x + ρ' x) * coulombKernel (nuclei a).position x =
        (∫ x, ρ x * coulombKernel (nuclei a).position x) +
          ∫ x, ρ' x * coulombKernel (nuclei a).position x := by
    intro a
    have hfun : (fun x : Space => (ρ x + ρ' x) * coulombKernel (nuclei a).position x) =
        fun x : Space =>
          (ρ x * coulombKernel (nuclei a).position x) +
            (ρ' x * coulombKernel (nuclei a).position x) := by
      funext x
      ring
    rw [hfun]
    exact integral_add (hρ a) (hρ' a)
  simp_rw [hInt]
  have hsum : ∑ a : ι, (nuclei a).charge *
      ((∫ x, ρ x * coulombKernel (nuclei a).position x) +
        ∫ x, ρ' x * coulombKernel (nuclei a).position x) =
      (∑ a : ι, (nuclei a).charge *
        ∫ x, ρ x * coulombKernel (nuclei a).position x) +
      (∑ a : ι, (nuclei a).charge *
        ∫ x, ρ' x * coulombKernel (nuclei a).position x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hsum]
  ring

/-! ## Single-determinant reduction -/

/-- On a single-determinant 1-RDM, the kernel diagonal is the occupied-orbital
density `∑ i, ‖φᵢ(x)‖²`. -/
theorem slater_kernel_diag_re {n : ℕ} (D : SlaterOrbitals n) (x : Space) :
    (SlaterOrbitals.kernel D x x).re = SlaterOrbitals.density D x := by
  unfold SlaterOrbitals.kernel SlaterOrbitals.density
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => star_mul_self_re (D.orbital i x)

/-- The energy computed from the single-determinant kernel equals the energy
computed from its diagonal density. -/
theorem vneOfSlater_eq_vneDensity {ι : Type*} [Fintype ι]
    (nuclei : ι → Nucleus) {n : ℕ} (D : SlaterOrbitals n) :
    vneOfKernel nuclei (SlaterOrbitals.kernel D) = vne nuclei (SlaterOrbitals.density D) := by
  unfold vneOfKernel
  simp_rw [slater_kernel_diag_re]

/-- Single-determinant reduction: the electron-nuclear attraction energy is
the negative sum over nuclei of the nuclear charge times the sum over occupied
spin orbitals of the one-electron Coulomb integrals. -/
theorem slater_vne_eq_orbital_sum
    {ι : Type*} [Fintype ι] (nuclei : ι → Nucleus) {n : ℕ}
    (D : SlaterOrbitals n)
    (hI : ∀ a i, Integrable
      (fun x : Space => ‖D.orbital i x‖ ^ 2 *
        coulombKernel (nuclei a).position x) volume) :
    vne nuclei (SlaterOrbitals.density D) =
      -∑ a, (nuclei a).charge *
        ∑ i : Fin n, ∫ x, ‖D.orbital i x‖ ^ 2 *
          coulombKernel (nuclei a).position x := by
  unfold vne SlaterOrbitals.density
  have hInt : ∀ a : ι,
      ∫ x, (∑ i : Fin n, ‖D.orbital i x‖ ^ 2) *
          coulombKernel (nuclei a).position x =
        ∑ i : Fin n, ∫ x, ‖D.orbital i x‖ ^ 2 *
          coulombKernel (nuclei a).position x := by
    intro a
    have hfun : (fun x : Space =>
        (∑ i : Fin n, ‖D.orbital i x‖ ^ 2) *
          coulombKernel (nuclei a).position x) =
        fun x : Space =>
          ∑ i : Fin n, (‖D.orbital i x‖ ^ 2 *
            coulombKernel (nuclei a).position x) := by
      funext x
      rw [Finset.sum_mul]
    rw [hfun]
    exact integral_fintype_sum
      (fun (i : Fin n) (x : Space) => ‖D.orbital i x‖ ^ 2 *
        coulombKernel (nuclei a).position x)
      (fun i => hI a i)
  simp_rw [hInt]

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

end VNE
