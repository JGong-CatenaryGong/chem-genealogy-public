import Mathlib.Basic.Real.Basic

/-!
# Two-body alpha-decay recoil energy partition: definitions

A parent nucleus at rest decays into a daughter of mass `m_R` and an alpha
particle of mass `m_α`.  Momentum conservation forces the two final momentum
magnitudes to be equal, and the disintegration energy `Q` is the sum of the two
nonrelativistic kinetic energies `p²/(2m)`.  The partition of `Q` between the
two bodies is then fixed by the masses alone.
-/

namespace RECOIL

/-- Nonrelativistic kinetic energy `p²/(2m)` of a body of mass `m` and momentum
magnitude `p`. -/
noncomputable def kineticEnergy (m p : ℝ) : ℝ := p ^ 2 / (2 * m)

/-- Total mass `m_R + m_α` of the two final bodies. -/
noncomputable def totalMass (mR ma : ℝ) : ℝ := mR + ma

/-- Fraction `m_R/(m_R+m_α)` of the disintegration energy carried by the alpha
particle. -/
noncomputable def alphaFraction (mR ma : ℝ) : ℝ := mR / (mR + ma)

/-- Fraction `m_α/(m_R+m_α)` of the disintegration energy carried by the
recoiling daughter. -/
noncomputable def recoilFraction (mR ma : ℝ) : ℝ := ma / (mR + ma)

/-- One-dimensional momentum conservation for a parent at rest: the two final
momenta are equal and opposite, so their signed sum vanishes. -/
def MomentumConservation (pR pa : ℝ) : Prop := pR + pa = 0

/-- The disintegration energy `Q` is the total final kinetic energy, both bodies
carrying the same momentum magnitude `p`. -/
def DisintegrationEnergy (mR ma p Q : ℝ) : Prop :=
  Q = kineticEnergy mR p + kineticEnergy ma p

end RECOIL
