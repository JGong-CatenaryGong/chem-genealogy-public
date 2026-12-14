/-
  Relation bridge layer for TH-000213 (Kato cusp conditions) and
  TH-000218 (exact Kohn–Sham ionization theorem / piecewise linearity).

  The two accepted interfaces describe different objects: the left side is a
  local scalar radial profile at particle coalescence, while the right side is
  a fractional-electron ground-state energy curve. This file defines the
  candidate symbol mappings examined by the relation analysis and concrete
  boundary witnesses. It does not assert an unsourced physical bridge.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ChemRelation

open ChemLean.KATO ChemLean.KSIPT

/-- Candidate direct symbol mapping: read the left radial profile as the right
energy function. This is the strongest definitional identification examined;
`exclusion_profile_as_energy_fails` refutes it as a universal reading. -/
def ProfileAsEnergy (c : CoulombRadialChannel) : ℝ → ℝ := c.radialProfile

/-- The right-hand `M = 0` affine-interpolation law on the closed unit interval,
written directly as a predicate on a real function. -/
def UnitIntervalAffine (E : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → E δ = (1 - δ) * E 0 + δ * E 1

/-- Concrete quadratic radial profile `f(r) = 1 + (-Z) r + r^2`. It satisfies
the electron–nuclear singular balance for charge `Z`, while being quadratic
rather than affine. -/
noncomputable def quadraticCuspProfile (Z : ℝ) : ℝ → ℝ :=
  fun r => 1 + (-Z) * r + r ^ 2

/-- Derivative of `quadraticCuspProfile Z` at any `x`. -/
theorem hasDerivAt_quadraticCuspProfile (Z x : ℝ) :
    HasDerivAt (quadraticCuspProfile Z) (-Z + 2 * x) x := by
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have hlin : HasDerivAt (fun r : ℝ => (-Z) * r) (-Z) x :=
    hasDerivAt_const_mul (x := x) (-Z)
  have h1 : HasDerivAt (fun r : ℝ => 1 + (-Z) * r) (0 + (-Z)) x := hconst.add hlin
  have h2 : HasDerivAt (fun r : ℝ => r ^ 2) ((2 : ℝ) * x ^ (2 - 1)) x :=
    hasDerivAt_pow 2 x
  have hsum := h1.add h2
  convert hsum using 1
  · ext r
    rfl
  · norm_num

/-- The quadratic profile as a left `CoulombRadialChannel` with `ℓ=0`, `μ=1`,
and `q = -Z`. -/
noncomputable def quadraticCuspChannel (Z : ℝ) : CoulombRadialChannel where
  radialProfile := quadraticCuspProfile Z
  angularMomentum := 0
  reducedMass := 1
  coulombCharge := -Z
  reducedMass_pos := by norm_num
  radial_differentiableAt_zero :=
    (hasDerivAt_quadraticCuspProfile Z 0).differentiableAt
  singular_balance := by
    have hd : deriv (quadraticCuspProfile Z) 0 = -Z := by
      simpa using (hasDerivAt_quadraticCuspProfile Z 0).deriv
    rw [hd]
    simp [quadraticCuspProfile]

/-- The quadratic channel realizes the electron–nuclear channel predicate. -/
theorem quadraticCuspChannel_isElectronNuclear (Z : ℝ) :
    IsElectronNuclear (quadraticCuspChannel Z) Z := by
  simp [IsElectronNuclear, quadraticCuspChannel]

end ChemRelation
