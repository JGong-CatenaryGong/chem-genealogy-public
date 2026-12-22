import ChemLean.Kernel.Units
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Definitions for TH-000260 (T-RDM): kinetic energy from the first-order reduced density matrix

空间坐标取三维欧氏空间 `Spatial = EuclideanSpace ℝ (Fin 3)`，数值以 bohr 计，能量以 hartree 计
（原子单位）。电子自旋指标取 `Spin = Fin 2`，卡片中的“自旋隐式求和”在 `gamma1` 与 `gamma2`
中显式写为对角自旋求和（与已形式化 1-RDM/2-RDM 的 `spinSummed` 约定一致）：对电子 1 的自旋
`s` 在同自旋分量上求和，其余电子的坐标尾积分在实空间体积测度上进行。

Spatial coordinates live in `Spatial = EuclideanSpace ℝ (Fin 3)` with numerical values in bohr,
and energies in hartree (atomic units). Electron spin labels lie in `Spin = Fin 2`; the card's
implicit spin summation is written explicitly as a diagonal spin sum in `gamma1` and `gamma2`
(matching the spin-summed convention of formalized 1-RDM/2-RDM interfaces).
-/

open MeasureTheory
open scoped InnerProductSpace Laplacian ComplexConjugate

noncomputable section

namespace TRDM

/-- Three-dimensional spatial position coordinate (in bohr). -/
abbrev Spatial : Type := EuclideanSpace ℝ (Fin 3)

/-- Electron spin label (`0` for spin-up, `1` for spin-down); summed diagonally for spin-summed kernels. -/
abbrev Spin : Type := Fin 2

/-- Product Lebesgue measure on the `n` spatial tail coordinates (electrons `2, …, n+1`, in bohr³). -/
def tailSpatialMeasure (n : ℕ) : Measure (Fin n → Spatial) :=
  Measure.pi fun _ : Fin n => (volume : Measure Spatial)

/-- Exchange antisymmetry of a many-electron wavefunction `Ψ(x, τ)` in space-spin coordinates:
swapping the spatial and spin coordinates of any two distinct electrons changes the sign. -/
def Antisymmetric {n : ℕ} (Ψ : (Fin (n + 1) → Spatial) → (Fin (n + 1) → Spin) → ℂ) : Prop :=
  ∀ (i j : Fin (n + 1)), i ≠ j → ∀ (x : Fin (n + 1) → Spatial) (τ : Fin (n + 1) → Spin),
    Ψ (x ∘ Equiv.swap i j) (τ ∘ Equiv.swap i j) = -Ψ x τ

/-- Normalization with explicit spin sum and iterated spatial integration:
`∑_{s, σ} ∫ dr₁ ∫ dz |Ψ(r₁, z; s, σ)|² = 1`, with integrability of each spin-channel density.
This is the spin-summed form of `∫ |Ψ|² dr₁⋯dr_N = 1` (N = n+1). -/
def IsNormalized {n : ℕ} (Ψ : (Fin (n + 1) → Spatial) → (Fin (n + 1) → Spin) → ℂ) : Prop :=
  (∀ (s : Spin) (σ : Fin n → Spin),
    Integrable (fun r : Spatial =>
      ∫ z : (Fin n → Spatial), Complex.normSq (Ψ (Fin.cons r z) (Fin.cons s σ)) ∂tailSpatialMeasure n)
      (volume : Measure Spatial)) ∧
  (∫ r : Spatial, ∑ s : Spin, ∑ σ : Fin n → Spin,
    ∫ z : (Fin n → Spatial), Complex.normSq (Ψ (Fin.cons r z) (Fin.cons s σ)) ∂tailSpatialMeasure n)
      = (1 : ℝ)

/-- A normalized, antisymmetric `N = n + 1` electron wavefunction (space-spin coordinates). -/
structure ElectronWavefunction (n : ℕ) where
  amplitude : (Fin (n + 1) → Spatial) → (Fin (n + 1) → Spin) → ℂ
  normalized : IsNormalized amplitude
  antisymmetric : Antisymmetric amplitude

/-- Spin-summed first-order reduced density kernel from a wavefunction:
`γ₁(r, r') = N ∑_{s, σ} ∫ Ψ*(r', z; s, σ) Ψ(r, z; s, σ) dz`, `N = n + 1`. -/
def gamma1 {n : ℕ} (Ψ : (Fin (n + 1) → Spatial) → (Fin (n + 1) → Spin) → ℂ)
    (r r' : Spatial) : ℂ :=
  ((n + 1 : ℕ) : ℂ) * ∑ s : Spin, ∑ σ : Fin n → Spin,
    (∫ z : (Fin n → Spatial),
      conj (Ψ (Fin.cons r' z) (Fin.cons s σ)) * Ψ (Fin.cons r z) (Fin.cons s σ)
        ∂tailSpatialMeasure n)

/-- 1-RDM kernel of a normalized antisymmetric wavefunction. -/
def oneRDM {n : ℕ} (W : ElectronWavefunction n) (r r' : Spatial) : ℂ :=
  gamma1 W.amplitude r r'

/-- Real diagonal electron density `ρ(r) = N ∑_{s, σ} ∫ |Ψ(r, z; s, σ)|² dz` (bohr⁻³). -/
def electronDensity {n : ℕ} (Ψ : (Fin (n + 1) → Spatial) → (Fin (n + 1) → Spin) → ℂ)
    (r : Spatial) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * ∑ s : Spin, ∑ σ : Fin n → Spin,
    (∫ z : (Fin n → Spatial), Complex.normSq (Ψ (Fin.cons r z) (Fin.cons s σ)) ∂tailSpatialMeasure n)

/-- Partial derivative of a kernel in its first slot in spatial direction `v`. -/
def partialDeriv1 (K : Spatial → Spatial → ℂ) (v x y : Spatial) : ℂ :=
  fderiv ℝ (fun u => K u y) x v

/-- Diagonal Laplacian limit `[∇²_{r₁} K(r₁, r₁')]_{r₁' = r₁}`: apply Mathlib's Laplacian `Δ`
on a real inner-product space to the first-slot slice `u ↦ K u r`, evaluated at `u = r`. -/
def laplacianFirstDiag (K : Spatial → Spatial → ℂ) (r : Spatial) : ℂ :=
  Δ (fun u => K u r) r

/-- Diagonal mixed partial trace `[∑_i ∂_{x_i} ∂_{y_i} K(x, y)]_{y = x}` in an orthonormal basis `b`. -/
def mixedTrace {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Spatial)
    (K : Spatial → Spatial → ℂ) (r : Spatial) : ℂ :=
  ∑ i, fderiv ℝ (fun y => partialDeriv1 K (b i) r y) r (b i)

/-- Kinetic energy functional in the exact Theory Card form (atomic units, `ħ = m_e = 1`):
`T = -1/2 ∫ [∇²_{r₁} K(r₁, r₁')]_{r₁' = r₁} dr₁`. -/
def kineticEnergyFromRDM (K : Spatial → Spatial → ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ∫ r : Spatial, laplacianFirstDiag K r ∂(volume : Measure Spatial)

/-- Dirichlet (mixed-gradient trace) form of the kinetic energy obtained by integration by parts:
`T_D = +1/2 ∫ [∑_i ∂_{x_i} ∂_{y_i} K(x, y)]_{y = x} dx`. -/
def dirichletEnergyFromRDM {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Spatial)
    (K : Spatial → Spatial → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∫ r : Spatial, mixedTrace b K r ∂(volume : Measure Spatial)

/-- Kinetic energy of a wavefunction computed through its 1-RDM `oneRDM W` by the card's formula. -/
def wavefunctionKineticEnergy {n : ℕ} (W : ElectronWavefunction n) : ℂ :=
  kineticEnergyFromRDM (oneRDM W)

/-- Occupation-weighted complex 1-RDM kernel in spatial orbitals `φ`:
`K(r, r') = ∑_k w_k φ_k(r) conj(φ_k(r'))`, the natural-orbital/mean-field form of a 1-RDM. -/
def orbitalMixtureKernel {κ : Type*} [Fintype κ] (w : κ → ℝ) (φ : κ → Spatial → ℂ)
    (r r' : Spatial) : ℂ :=
  ∑ k, (w k : ℂ) * (conj (φ k r') * φ k r)

/-- Real isotropic Gaussian orbital `exp(-a ‖r‖²)` (real-valued). -/
def gaussianOrbital (a : ℝ) (r : Spatial) : ℝ :=
  Real.exp (-a * ‖r‖ ^ 2)

/-- Rank-one Gaussian 1-RDM kernel `K(r, r') = c φ(r) φ(r')` (real orbital, complex kernel). -/
def gaussianKernel (c a : ℝ) (r r' : Spatial) : ℂ :=
  ((c * gaussianOrbital a r * gaussianOrbital a r' : ℝ) : ℂ)

/-- Spin-polarized one-electron Gaussian wavefunction on `Fin 1` spatial and spin coordinates:
spin component `0` carries the Gaussian spatial amplitude `C exp(-a ‖r‖²)`, spin component `1` is zero. -/
def gaussianWavefunction (a C : ℝ) (x : Fin 1 → Spatial) (τ : Fin 1 → Spin) : ℂ :=
  if τ 0 = (0 : Spin) then ((C * gaussianOrbital a (x 0) : ℝ) : ℂ) else 0

/-- Spin-summed second-order reduced density kernel for `N = m + 2` electrons:
`γ₂(r₁, r₂, r₁', r₂') = N(N-1) ∑_{s₁, s₂, σ} ∫ Ψ*(r₁', r₂', z; s₁, s₂, σ) Ψ(r₁, r₂, z; s₁, s₂, σ) dz`. -/
def gamma2 {m : ℕ} (Ψ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ)
    (r1 r2 r1' r2' : Spatial) : ℂ :=
  (((m + 2) * (m + 1) : ℕ) : ℂ) * ∑ s₁ : Spin, ∑ s₂ : Spin, ∑ σ : Fin m → Spin,
    (∫ z : (Fin m → Spatial),
      conj (Ψ (Fin.cons r1' (Fin.cons r2' z)) (Fin.cons s₁ (Fin.cons s₂ σ))) *
        Ψ (Fin.cons r1 (Fin.cons r2 z)) (Fin.cons s₁ (Fin.cons s₂ σ))
        ∂tailSpatialMeasure m)

/-- Real pair density `γ₂(r₁, r₂, r₁, r₂)` (spin-summed, bohr⁻⁶). -/
def pairDensity {m : ℕ} (Ψ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ)
    (r1 r2 : Spatial) : ℝ :=
  ((m + 2 : ℕ) * (m + 1 : ℕ) : ℝ) * ∑ s₁ : Spin, ∑ s₂ : Spin, ∑ σ : Fin m → Spin,
    (∫ z : (Fin m → Spatial),
      Complex.normSq (Ψ (Fin.cons r1 (Fin.cons r2 z)) (Fin.cons s₁ (Fin.cons s₂ σ)))
        ∂tailSpatialMeasure m)

/-- Nuclear-electron attraction energy `V_ne = -∑_a Z_a ∫ ρ(r₁) / |R_a - r₁| dr₁`
(nuclear index `a : A`, distances are Euclidean norms in bohr). -/
def nuclearElectronAttraction {A : Type*} [Fintype A] (Z : A → ℝ) (Rnuc : A → Spatial)
    (ρ : Spatial → ℝ) : ℝ :=
  -∑ a : A, Z a * ∫ r : Spatial, ρ r / ‖Rnuc a - r‖ ∂(volume : Measure Spatial)

/-- Electron-electron repulsion energy `V_ee = 1/2 ∫∫ pairDensity(r₁, r₂) / |r₁ - r₂| dr₁ dr₂`. -/
def electronElectronRepulsion (pd : Spatial → Spatial → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ r1 : Spatial, ∫ r2 : Spatial,
    pd r1 r2 / ‖r1 - r2‖ ∂(volume : Measure Spatial) ∂(volume : Measure Spatial)

/-- Nuclear-nuclear repulsion `V_nn = ∑_{a < b} Z_a Z_b / |R_a - R_b|` for a linearly ordered
finite nuclear label type `A`. -/
def nuclearNuclearRepulsion {A : Type*} [Fintype A] [LinearOrder A] (Z : A → ℝ) (Rnuc : A → Spatial) : ℝ :=
  ∑ a : A, ∑ b : A,
    if a < b then Z a * Z b / ‖Rnuc a - Rnuc b‖ else 0

/-- Exact electronic energy functional in atomic units:
`E_elec = T[γ₁] + V_ne[γ₁(r,r)] + V_ee[γ₂(r₁,r₂,r₁,r₂)]` for an `N = m + 2` electron wavefunction.
`T[γ₁]` is the Laplacian integral `kineticEnergyFromRDM` applied to `gamma1` of `Ψ`. -/
def electronicEnergy {A : Type*} [Fintype A] (Z : A → ℝ) (Rnuc : A → Spatial)
    {m : ℕ} (Ψ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ) : ℂ :=
  kineticEnergyFromRDM (gamma1 (n := m + 1) Ψ) +
    ((nuclearElectronAttraction Z Rnuc (electronDensity (n := m + 1) Ψ) : ℝ) : ℂ) +
    ((electronElectronRepulsion (pairDensity (m := m) Ψ) : ℝ) : ℂ)

/-- Total energy at fixed nuclei: `E_total = E_elec + V_nn`. -/
def totalEnergy {A : Type*} [Fintype A] [LinearOrder A] (Z : A → ℝ) (Rnuc : A → Spatial)
    {m : ℕ} (Ψ : (Fin (m + 2) → Spatial) → (Fin (m + 2) → Spin) → ℂ) : ℂ :=
  electronicEnergy Z Rnuc Ψ + ((nuclearNuclearRepulsion Z Rnuc : ℝ) : ℂ)

/-- Atomic-units convention record (reusing `ChemLean.Kernel.QuantityConvention`):
lengths in bohr, energies in hartree (`ħ = m_e = e = 4π ε₀ = 1`), spin sums implicit/diagonal. -/
def atomicUnitsConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "gamma_1, gamma_2, T, V_ne, V_ee, V_nn, E_elec, E_total"
  unit := "hartree (energy), bohr (length), bohr^-3 (1-RDM kernel and density), bohr^-6 (pair density)"
  reference := "atomic units (hartree energy zero at separated particles/electrons); fixed nuclei; diagonal spin-summed real-space convention"

end TRDM
