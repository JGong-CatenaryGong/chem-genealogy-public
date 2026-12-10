import Definitions
import Proofs

/-!
# Two-body alpha-decay recoil energy partition: statements

Card-facing restatements.  Each `card_*` theorem is the Lean counterpart of one
sentence of the theory card `TH-000141`.
-/

namespace RECOIL

namespace Card

/-- Card: "`m_R v_R = m_α v_α`" — momentum conservation for a parent at rest makes
the two momentum magnitudes equal. -/
theorem card_momentum_conservation {pR pa : ℝ} (h : MomentumConservation pR pa) :
    pR ^ 2 = pa ^ 2 :=
  momentum_sq_eq_of_conservation h

/-- Card: "`Q = p_R²/(2m_R) + p_α²/(2m_α)`" — the disintegration energy is the
total final kinetic energy. -/
theorem card_energy_sum {mR ma p Q : ℝ} (hQ : DisintegrationEnergy mR ma p Q) :
    kineticEnergy mR p + kineticEnergy ma p = Q :=
  energy_sum hQ

/-- Card: "`E_α = Q m_R/(m_R+m_α)`" — the alpha particle's share of `Q`. -/
theorem card_alpha_energy {mR ma p Q : ℝ} (hmR : 0 < mR) (hma : 0 < ma)
    (hQ : DisintegrationEnergy mR ma p Q) :
    kineticEnergy ma p = Q * mR / (mR + ma) :=
  alpha_energy hmR hma hQ

/-- Card: "`E_R = Q m_α/(m_R+m_α)`" — the recoil daughter's share of `Q`. -/
theorem card_daughter_energy {mR ma p Q : ℝ} (hmR : 0 < mR) (hma : 0 < ma)
    (hQ : DisintegrationEnergy mR ma p Q) :
    kineticEnergy mR p = Q * ma / (mR + ma) :=
  daughter_energy hmR hma hQ

/-- Card: "`E_R/E_α = m_α/m_R`" — the recoil-to-alpha energy ratio is the inverse
mass ratio. -/
theorem card_energy_ratio {mR ma p : ℝ} (hmR : 0 < mR) (hma : 0 < ma) (hp : p ≠ 0) :
    kineticEnergy mR p / kineticEnergy ma p = ma / mR :=
  energy_ratio hmR hma hp

/-- Card: the two-body partition of the disintegration energy, both shares at
once. -/
theorem card_recoil_partition {mR ma p Q : ℝ} (hmR : 0 < mR) (hma : 0 < ma)
    (hQ : DisintegrationEnergy mR ma p Q) :
    kineticEnergy ma p = Q * mR / (mR + ma) ∧
      kineticEnergy mR p = Q * ma / (mR + ma) :=
  recoil_partition hmR hma hQ

/-- Card: the partition fractions sum to one. -/
theorem card_fractions_sum_one {mR ma : ℝ} (hmR : 0 < mR) (hma : 0 < ma) :
    alphaFraction mR ma + recoilFraction mR ma = 1 :=
  fractions_sum_one hmR hma

end Card

end RECOIL
