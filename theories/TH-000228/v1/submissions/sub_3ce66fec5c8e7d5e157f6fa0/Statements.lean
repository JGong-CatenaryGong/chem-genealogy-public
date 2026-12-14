import Definitions

/-!
# CRABI — statements
-/

namespace CRABI

/-- `|B⟩` has norm 1: `⟨B,B⟩ = 1`. -/
def brightNormStatement (N : ℕ) : Prop :=
  0 < N → dot (bright N) (bright N) = 1

/-- `|G,1⟩` and `|B⟩` are orthogonal. -/
def brightOrthogonalStatement (N : ℕ) : Prop :=
  dot (photon N) (bright N) = 0

/-- The cavity couples to `|B⟩` with matrix element `⟨G,1|H|B⟩ = g√N`. -/
def couplingStatement (g : ℝ) (N : ℕ) : Prop :=
  ∀ ω : ℝ, ((ham N ω g (bright N)).1) = coupling g N

/-- The dressed states `(1/√2)(|G,1⟩ ± |B⟩)` are eigenstates of `H` with
eigenvalues `ω_c ± g√N`. -/
def dressedEigenStatement (ω g : ℝ) (N : ℕ) : Prop :=
  ∀ σ : ℝ, σ ^ 2 = 1 →
    ham N ω g (dressed N σ) = smulS (dressedEnergy ω g N σ) (dressed N σ)

/-- The splitting is `2 g √N`. -/
def splittingStatement (ω g : ℝ) (N : ℕ) : Prop :=
  0 < N → g > 0 →
    dressedEnergy ω g N 1 - ω - (dressedEnergy ω g N (-1) - ω) = splitting g N

/-- At `N = 1` the splitting reduces to the Jaynes–Cummings value `2g`. -/
def jcReductionStatement (g : ℝ) : Prop :=
  splitting g 1 = 2 * g

/-- A dark combination (`Σ c_j = 0`) is decoupled from the cavity and is an
eigenstate of `H` with eigenvalue `ω_c`. -/
def darkStatement (ω g : ℝ) (N : ℕ) : Prop :=
  ∀ c : Fin N → ℝ, isDark c →
    ham N ω g (dark c) = smulS ω (dark c) ∧ (ham N ω g (dark c)).1 = 0

/-- A dark combination is orthogonal to the bright state. -/
def darkOrthogonalStatement (N : ℕ) : Prop :=
  ∀ c : Fin N → ℝ, isDark c → dot (dark c) (bright N) = 0

/-- The dark subspace (`Σ c_j = 0`) has dimension `N - 1`. -/
def darkDimensionStatement (N : ℕ) : Prop :=
  0 < N → Module.finrank ℝ (LinearMap.ker (sumLM N)) = N - 1

/-- The collective coupling grows as `√N`; the splitting is increasing in `N`. -/
def monotoneStatement (g : ℝ) (N : ℕ) : Prop :=
  0 < g → splitting g N < splitting g (N + 1)

/-- The two dressed levels form a kernel spectral model with ground level
`E_-` and first excited level `E_+`. -/
def spectralModelStatement (ω g : ℝ) (N : ℕ) : Prop :=
  0 < g → ∃ M : ChemLean.Kernel.SpectralModel,
    M.energy 0 = ω - g * Real.sqrt (N : ℝ) ∧ M.energy 1 = ω + g * Real.sqrt (N : ℝ)

/-- Composite of the card's main claims. -/
def Result (ω g : ℝ) (N : ℕ) : Prop :=
  0 < N → 0 < g →
    brightNormStatement N ∧ brightOrthogonalStatement N ∧ couplingStatement g N ∧
    dressedEigenStatement ω g N ∧ splittingStatement ω g N ∧
    jcReductionStatement g ∧ darkStatement ω g N ∧
    darkOrthogonalStatement N ∧ darkDimensionStatement N

end CRABI
