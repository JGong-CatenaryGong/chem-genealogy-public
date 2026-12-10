import Definitions
import ChemLean.Kernel.Units
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Two-body alpha-decay recoil energy partition: proofs

Main chain of the argument, all in the nonrelativistic two-body model:

* momentum conservation makes the two momentum magnitudes equal
  (`momentum_sq_eq_of_conservation`);
* `Q = p²/(2m_R) + p²/(2m_α)` is solved for `p²/(2m_α)` and `p²/(2m_R)`,
  giving the partition fractions `m_R/(m_R+m_α)` and `m_α/(m_R+m_α)`;
* the ratio of the two energies is the inverse mass ratio, and the two
  energies add up to `Q`.
-/

namespace RECOIL

/-- Momentum conservation for a parent at rest implies equal momentum squares. -/
theorem momentum_sq_eq_of_conservation {pR pa : ℝ} (h : MomentumConservation pR pa) :
    pR ^ 2 = pa ^ 2 := by
  unfold MomentumConservation at h
  have hp : pR = -pa := by linarith
  rw [hp]
  ring

/-- The alpha particle carries the fraction `m_R/(m_R+m_α)` of the disintegration
energy. -/
theorem alpha_energy {mR ma p Q : ℝ} (hmR : 0 < mR) (hma : 0 < ma)
    (hQ : DisintegrationEnergy mR ma p Q) :
    kineticEnergy ma p = Q * mR / (mR + ma) := by
  unfold DisintegrationEnergy at hQ
  unfold kineticEnergy at hQ ⊢
  have hmR0 : mR ≠ 0 := ne_of_gt hmR
  have hma0 : ma ≠ 0 := ne_of_gt hma
  have hsum : mR + ma ≠ 0 := ne_of_gt (add_pos hmR hma)
  field_simp at hQ ⊢
  nlinarith [hQ]

/-- The recoiling daughter carries the fraction `m_α/(m_R+m_α)` of the
disintegration energy. -/
theorem daughter_energy {mR ma p Q : ℝ} (hmR : 0 < mR) (hma : 0 < ma)
    (hQ : DisintegrationEnergy mR ma p Q) :
    kineticEnergy mR p = Q * ma / (mR + ma) := by
  unfold DisintegrationEnergy at hQ
  unfold kineticEnergy at hQ ⊢
  have hmR0 : mR ≠ 0 := ne_of_gt hmR
  have hma0 : ma ≠ 0 := ne_of_gt hma
  have hsum : mR + ma ≠ 0 := ne_of_gt (add_pos hmR hma)
  field_simp at hQ ⊢
  nlinarith [hQ]

/-- The two-body partition of the disintegration energy: the alpha particle gets
`Q m_R/(m_R+m_α)` and the recoil daughter gets `Q m_α/(m_R+m_α)`. -/
theorem recoil_partition {mR ma p Q : ℝ} (hmR : 0 < mR) (hma : 0 < ma)
    (hQ : DisintegrationEnergy mR ma p Q) :
    kineticEnergy ma p = Q * mR / (mR + ma) ∧
      kineticEnergy mR p = Q * ma / (mR + ma) :=
  ⟨alpha_energy hmR hma hQ, daughter_energy hmR hma hQ⟩

/-- The two kinetic energies add up to the disintegration energy `Q`. -/
theorem energy_sum {mR ma p Q : ℝ} (hQ : DisintegrationEnergy mR ma p Q) :
    kineticEnergy mR p + kineticEnergy ma p = Q :=
  hQ.symm

/-- The ratio of the recoil energy to the alpha energy is the inverse mass ratio
`m_α/m_R`. -/
theorem energy_ratio {mR ma p : ℝ} (hmR : 0 < mR) (hma : 0 < ma) (hp : p ≠ 0) :
    kineticEnergy mR p / kineticEnergy ma p = ma / mR := by
  unfold kineticEnergy
  have hmR0 : mR ≠ 0 := ne_of_gt hmR
  have hma0 : ma ≠ 0 := ne_of_gt hma
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  field_simp

/-- The two partition fractions add up to one. -/
theorem fractions_sum_one {mR ma : ℝ} (hmR : 0 < mR) (hma : 0 < ma) :
    alphaFraction mR ma + recoilFraction mR ma = 1 := by
  unfold alphaFraction recoilFraction
  have hsum : mR + ma ≠ 0 := ne_of_gt (add_pos hmR hma)
  field_simp

/-- The alpha energy in terms of the partition fraction. -/
theorem alpha_energy_eq_fraction {mR ma p Q : ℝ} (hmR : 0 < mR) (hma : 0 < ma)
    (hQ : DisintegrationEnergy mR ma p Q) :
    kineticEnergy ma p = Q * alphaFraction mR ma := by
  rw [alpha_energy hmR hma hQ]
  unfold alphaFraction
  rw [mul_div_assoc]

/-- The recoil energy in terms of the partition fraction. -/
theorem daughter_energy_eq_fraction {mR ma p Q : ℝ} (hmR : 0 < mR) (hma : 0 < ma)
    (hQ : DisintegrationEnergy mR ma p Q) :
    kineticEnergy mR p = Q * recoilFraction mR ma := by
  rw [daughter_energy hmR hma hQ]
  unfold recoilFraction
  rw [mul_div_assoc]

/-- Kernel tie-in: a disintegration energy given in joule round-trips through the
kernel's SI-unit interface. -/
theorem decay_energy_in_joule (Q : ℝ) :
    ChemLean.Kernel.SIUnit.valueIn ChemLean.Kernel.SIUnit.joule
        (ChemLean.Kernel.SIUnit.ofValue ChemLean.Kernel.SIUnit.joule Q) = Q :=
  ChemLean.Kernel.SIUnit.valueIn_ofValue ChemLean.Kernel.SIUnit.joule Q

/-- Nonvanishing witness: the `²³⁸U → ²³⁴Th + α` mass numbers with `Q = 4.27`
(in arbitrary energy units) give the alpha fraction `117/119`, the recoil
fraction `2/119`, and a partition that sums back to `Q`. -/
theorem witness_uranium_238 :
    alphaFraction 234 4 = 117 / 119 ∧ recoilFraction 234 4 = 2 / 119 ∧
      (427 / 100 : ℝ) * alphaFraction 234 4 +
          (427 / 100) * recoilFraction 234 4 = 427 / 100 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [alphaFraction, recoilFraction]

/-- Nonvanishing witness: equal masses split the disintegration energy in half. -/
theorem witness_equal_masses :
    alphaFraction 1 1 = 1 / 2 ∧ recoilFraction 1 1 = 1 / 2 := by
  refine ⟨?_, ?_⟩ <;> norm_num [alphaFraction, recoilFraction]

end RECOIL
