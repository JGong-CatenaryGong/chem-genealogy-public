import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range

noncomputable section

open Filter Asymptotics
open scoped BigOperators Topology

namespace R12F12

/-- Three-dimensional Cartesian electron position. -/
abbrev Position : Type := Fin 3 → ℝ

/-- Interelectronic distance `r₁₂ = |r₁ - r₂|`. -/
def r12 (r₁ r₂ : Position) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (r₁ i - r₂ i) ^ 2)

lemma r12_nonneg (r₁ r₂ : Position) : 0 ≤ r12 r₁ r₂ :=
  Real.sqrt_nonneg _

lemma r12_self (r : Position) : r12 r r = 0 := by
  simp [r12]

/-- A geminal factor `g` is explicitly correlated at short distance if its
short-distance expansion starts with a nonzero term proportional to `r₁₂`:
`g(r) = c * r + o(r)` as `r → 0⁺` with `c ≠ 0`. -/
def IsExplicitlyCorrelatedFactor (g : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧
    (fun r : ℝ => g r - c * r) =o[𝓝[>] (0 : ℝ)] (fun r : ℝ => r)

/-- The pure R12 geminal factor `g(r) = r` is explicitly correlated. -/
lemma pure_r12_factor_isExplicitlyCorrelated :
    IsExplicitlyCorrelatedFactor (fun r : ℝ => r) := by
  refine ⟨1, one_ne_zero, ?_⟩
  have hzero : (fun r : ℝ => r - 1 * r) = fun _ : ℝ => (0 : ℝ) := by
    funext r; ring
  rw [hzero]
  refine isLittleO_iff.2 ?_
  intro c hc
  filter_upwards with r
  simp only [norm_zero, Real.norm_eq_abs]
  exact mul_nonneg hc.le (abs_nonneg r)

/-- First-order correlated two-electron wavefunction: the usual orbital part plus
a nonzero geminal correction depending on `r₁₂` through an explicitly correlated
factor. -/
structure FirstOrderCorrelatedWavefunction where
  orbitalPart : Position → Position → ℝ
  geminalCoeff : ℝ
  geminalFactor : ℝ → ℝ
  geminalCoeff_ne_zero : geminalCoeff ≠ 0
  geminal_correlated : IsExplicitlyCorrelatedFactor geminalFactor

/-- Value of the first-order correlated wavefunction at `(r₁, r₂)`. -/
def FirstOrderCorrelatedWavefunction.value (ψ : FirstOrderCorrelatedWavefunction)
    (r₁ r₂ : Position) : ℝ :=
  ψ.orbitalPart r₁ r₂ + ψ.geminalCoeff * ψ.geminalFactor (r12 r₁ r₂)

/-- Unpacking lemma: the geminal factor of any first-order correlated
wavefunction has a nonzero leading `r₁₂` term near `r₁₂ = 0⁺`. -/
lemma FirstOrderCorrelatedWavefunction.has_r12_expansion
    (ψ : FirstOrderCorrelatedWavefunction) :
    ∃ c : ℝ, c ≠ 0 ∧
      (fun r : ℝ => ψ.geminalFactor r - c * r) =o[𝓝[>] (0 : ℝ)] (fun r : ℝ => r) :=
  ψ.geminal_correlated

/-- The pure R12 wavefunction with arbitrary orbital part and nonzero
coefficient on the geminal factor `r₁₂`. -/
def pureR12Wavefunction (orbital : Position → Position → ℝ) (c : ℝ) (hc : c ≠ 0) :
    FirstOrderCorrelatedWavefunction where
  orbitalPart := orbital
  geminalCoeff := c
  geminalFactor := fun r => r
  geminalCoeff_ne_zero := hc
  geminal_correlated := pure_r12_factor_isExplicitlyCorrelated

/-- Power-law decay profile `n ↦ n^{-p}` on natural numbers. -/
def decay (p : ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-(p : ℝ))

lemma decay_nonneg (p n : ℕ) : 0 ≤ decay p n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- Partial-wave energy data for a second-order closed-shell electron pair.
`increment ℓ` is the channel-`ℓ` energy increment `ΔE_ℓ = E_ℓ - E_{ℓ-1}` for
`ℓ ≥ 1` (with the harmless indexing convention `increment 0 = 0`).
`exponent` and `boundConstant` encode the per-channel asymptotic bound
`|ΔE_ℓ| ≤ boundConstant * ℓ^{-exponent}`. -/
structure PartialWaveModel where
  increment : ℕ → ℝ
  increment_zero : increment 0 = 0
  exponent : ℕ
  boundConstant : ℝ
  boundConstant_pos : 0 < boundConstant
  increment_bound : ∀ ℓ : ℕ, 1 ≤ ℓ →
    |increment ℓ| ≤ boundConstant * decay exponent ℓ

/-- Energy `E_L` obtained by retaining all one-particle angular-momentum
channels `ℓ ≤ L`. -/
def PartialWaveModel.truncatedEnergy (M : PartialWaveModel) (L : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (L + 1), M.increment k

/-- Complete-basis limit `E_∞ = ∑_{ℓ ≥ 0} ΔE_ℓ` (with `ΔE_0 = 0`). -/
def PartialWaveModel.completeEnergy (M : PartialWaveModel) : ℝ :=
  ∑' k : ℕ, M.increment k

/-- Unpacking lemma for the per-channel decay assumption of a partial-wave model. -/
lemma PartialWaveModel.channel_bound (M : PartialWaveModel) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → |M.increment ℓ| ≤ M.boundConstant * decay M.exponent ℓ :=
  M.increment_bound

/-- Conventional orbital-only second-order pair model: its partial-wave
increments satisfy `ΔE_ℓ = O(ℓ^{-4})`. -/
structure ConventionalPairModel where
  model : PartialWaveModel
  exponent_eq_four : model.exponent = 4

/-- R12–F12 explicitly correlated second-order pair model: an explicitly
correlated first-order wavefunction together with increments satisfying
`ΔE_ℓ^{F12} = O(ℓ^{-8})`. -/
structure F12PairModel where
  model : PartialWaveModel
  wavefunction : FirstOrderCorrelatedWavefunction
  exponent_eq_eight : model.exponent = 8

/-- Canonical non-vacuous conventional model with increments `ΔE_ℓ = ℓ^{-4}`
for `ℓ ≥ 1` (and `ΔE_0 = 0`). -/
def unitDecayModel (p : ℕ) : PartialWaveModel where
  increment ℓ := if ℓ = 0 then 0 else decay p ℓ
  increment_zero := by simp
  exponent := p
  boundConstant := 1
  boundConstant_pos := one_pos
  increment_bound := by
    intro ℓ hℓ
    have hℓ0 : ℓ ≠ 0 := by omega
    simp only [hℓ0, ite_false, one_mul]
    rw [abs_of_nonneg (decay_nonneg p ℓ)]

/-- A concrete conventional pair model instantiating the decay exponent 4. -/
def exampleConventionalModel : ConventionalPairModel where
  model := unitDecayModel 4
  exponent_eq_four := rfl

/-- A concrete R12–F12 pair model instantiating the decay exponent 8 with a
pure R12 geminal factor `r₁₂`. -/
def exampleF12Model : F12PairModel where
  model := unitDecayModel 8
  wavefunction := pureR12Wavefunction (fun _ _ => 0) 1 one_ne_zero
  exponent_eq_eight := rfl

end R12F12
