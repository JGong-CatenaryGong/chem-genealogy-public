import Definitions

open scoped BigOperators

namespace VPT2

noncomputable section

/-- Under the nonvanishing-denominator condition `Regular M`, the zero-point
energy (ZPE) `G(0)` of the compact VPT2 energy is
`G0 + Σ_r ω_r/2 + Σ_{s≥r} χ_rs/4`. -/
theorem zeroPointEnergy_eq_formula {N : ℕ} (M : VPT2Model N) (hregular : Regular M) :
    zeroPointEnergy M =
      M.G0 + (∑ r : Fin N, M.omega r / 2) +
        ∑ p ∈ orderedPairs N, chi M p.1 p.2 / 4 := by
  have hnonzero : ∀ r : Fin N, M.omega r ≠ 0 := hregular.1
  clear hnonzero
  unfold zeroPointEnergy vpt2Energy groundState
  simp only [Nat.cast_zero, zero_add]
  have hH : (∑ x : Fin N, M.omega x * (1 / 2 : ℝ)) =
      ∑ r : Fin N, M.omega r / 2 := by
    apply Finset.sum_congr rfl
    intro r hr
    ring
  have hA : (∑ p ∈ orderedPairs N,
        chi M p.1 p.2 * (1 / 2 : ℝ) * (1 / 2)) =
      ∑ p ∈ orderedPairs N, chi M p.1 p.2 / 4 := by
    apply Finset.sum_congr rfl
    intro p hp
    ring
  rw [hH, hA]

/-- Under the same regularity condition, the ZPE decomposes into its harmonic
and anharmonic pieces. -/
theorem zeroPointEnergy_eq_harmonic_add_anharmonic {N : ℕ} (M : VPT2Model N)
    (hregular : Regular M) :
    zeroPointEnergy M = M.G0 + harmonicZeroPoint M + anharmonicZeroPoint M := by
  rw [zeroPointEnergy_eq_formula M hregular]
  rfl

/-- A Fermi-type (1:2) resonance `ω_s = 2ω_r` makes the diagonal VPT2
coefficient formula singular; hence the model is not `Regular`. -/
theorem not_regular_of_fermi {N : ℕ} (M : VPT2Model N) (r s : Fin N)
    (h : 2 * M.omega r - M.omega s = 0) : ¬ Regular M := by
  intro hreg
  exact (hreg.2.1 r s).2 h

/-- The same Fermi condition in the sign convention explicitly used in the
Theory Card, `ω_s - 2ω_r = 0`. -/
theorem not_regular_of_fermi_sign {N : ℕ} (M : VPT2Model N) (r s : Fin N)
    (h : M.omega s - 2 * M.omega r = 0) : ¬ Regular M := by
  apply not_regular_of_fermi
  calc
    2 * M.omega r - M.omega s = -(M.omega s - 2 * M.omega r) := by ring
    _ = 0 := by rw [h, neg_zero]

/-- A combination resonance `ω_t = ω_r + ω_s` makes the off-diagonal
coefficient formula singular. -/
theorem not_regular_of_combination {N : ℕ} (M : VPT2Model N) (r s t : Fin N)
    (h : M.omega r + M.omega s - M.omega t = 0) : ¬ Regular M := by
  intro hreg
  exact (hreg.2.2 r s t).2.2.2 h

/-- The remaining sign choices `ω_t = -ω_r - ω_s`, `ω_s = ω_r + ω_t`, and
`ω_r = ω_s + ω_t` similarly make a denominator in Eq. (24) vanish. -/
theorem not_regular_of_combination_plus {N : ℕ} (M : VPT2Model N) (r s t : Fin N)
    (h : M.omega r + M.omega s + M.omega t = 0) : ¬ Regular M := by
  intro hreg
  exact (hreg.2.2 r s t).1 h

theorem not_regular_of_combination_rs {N : ℕ} (M : VPT2Model N) (r s t : Fin N)
    (h : M.omega r - M.omega s + M.omega t = 0) : ¬ Regular M := by
  intro hreg
  exact (hreg.2.2 r s t).2.1 h

theorem not_regular_of_combination_sr {N : ℕ} (M : VPT2Model N) (r s t : Fin N)
    (h : -M.omega r + M.omega s + M.omega t = 0) : ¬ Regular M := by
  intro hreg
  exact (hreg.2.2 r s t).2.2.1 h

end

end VPT2
