/-
Concrete witness and non-vacuity checks for TH-000265.

The witness uses a two-level transition state in a fixed symmetry sector, with
unit Planck constant (`h = 1`), unit reactant density (`ρ ≡ 1`), threshold
`E0 = 0`, and orthogonal-mode energies `ε_0^‡ = 1`, `ε_1^‡ = 2` (in J).  The
chosen constants are simple positive numbers used only to check that the rate
law is non-vacuous; they are not claims about the numerical values of physical
constants.
-/
import Statements
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace RRKM

namespace Witness

noncomputable section

/-- Simple positive constants used only for the witness (`h = 1`). -/
def physConstants : ChemLean.Kernel.PhysicalConstants :=
  { R := 1, F := 1, kB := 1, NA := 1, eCharge := 1, h := 1, cLight := 1,
    R_pos := by norm_num, F_pos := by norm_num, kB_pos := by norm_num,
    NA_pos := by norm_num, eCharge_pos := by norm_num, h_pos := by norm_num,
    cLight_pos := by norm_num, R_eq := by norm_num, F_eq := by norm_num }

/-- Two orthogonal-mode transition-state levels at energies `1` and `2`, with
threshold `0`, unit density, and unit Planck constant. -/
def channel : Channel (Fin 2) where
  constants := physConstants
  sectorLabel := "witness: fixed conserved-symmetry sector"
  threshold := 0
  tsEnergy := fun j => if (j : ℕ) = 0 then 1 else 2
  density := fun _ => 1

/-- The transition-state sum of the witness is the sum of two step functions. -/
lemma tsSum_channel (ε : ℝ) :
    tsSum channel ε = theta (ε - 1) + theta (ε - 2) := by
  unfold tsSum channel
  simp

/-- The witness rate as a function of the energy. -/
lemma rate_channel (E : ℝ) :
    rate channel E = if E < 0 then 0 else theta (E - 1) + theta (E - 2) := by
  unfold rate
  have hthr : channel.threshold = 0 := rfl
  have hh : channel.constants.h = 1 := rfl
  have hdens : channel.density E = 1 := rfl
  rw [hthr, hh, hdens]
  by_cases hE : E < 0
  · simp [hE]
  · rw [ite_eq_right hE, ite_eq_right hE, sub_zero, tsSum_channel]
    simp

/-- Below threshold the rate vanishes. -/
lemma rate_at_neg_one : rate channel (-1) = 0 := by
  rw [rate_channel]
  norm_num

/-- Just above threshold but below the lowest transition-state level, the rate is
still zero: crossing `E0` alone does not open the channel. -/
lemma rate_at_half : rate channel (1 / 2) = 0 := by
  rw [rate_channel]
  unfold theta
  norm_num

/-- At excess energy `1` the level at `ε_0^‡ = 1` contributes with `Θ(0) = 1`. -/
lemma rate_at_one : rate channel 1 = 1 := by
  rw [rate_channel]
  unfold theta
  norm_num

/-- At excess energy `3/2` exactly one transition-state level is open. -/
lemma rate_at_three_halves : rate channel (3 / 2) = 1 := by
  rw [rate_channel]
  unfold theta
  norm_num

/-- At excess energy `2` both levels are open, including the boundary contribution
`Θ(2 - 2) = Θ(0) = 1`. -/
lemma rate_at_two : rate channel 2 = 2 := by
  rw [rate_channel]
  unfold theta
  norm_num

/-- At excess energy `3` both levels are open and the rate equals the level count. -/
lemma rate_at_three : rate channel 3 = 2 := by
  rw [rate_channel]
  unfold theta
  norm_num

/-- The rate at excess energy `3/2` is positive, so the main theorem has a
non-vacuous positive-rate instance. -/
lemma rate_at_three_halves_pos : 0 < rate channel (3 / 2) := by
  rw [rate_at_three_halves]
  norm_num

/-- Duplicating every level twice doubles the transition-state sum and the rate at
excess energy `3/2`; this realizes the path-degeneracy convention of the card. -/
lemma pathLift_rate : rate (channel.pathLift 2) (3 / 2) = 2 := by
  have hE : (channel.pathLift 2).threshold < (3 / 2 : ℝ) := by
    norm_num [channel, Channel.pathLift]
  have hρ : 0 < (channel.pathLift 2).density (3 / 2) := by
    norm_num [channel, Channel.pathLift]
  have hts : tsSum channel (3 / 2) = 1 := by
    rw [tsSum_channel]
    unfold theta
    norm_num
  have hsum : tsSum (channel.pathLift 2) (3 / 2 - (channel.pathLift 2).threshold) = 2 := by
    have hX : (3 / 2 : ℝ) - (channel.pathLift 2).threshold = 3 / 2 := by
      simp [channel, Channel.pathLift]
    rw [hX, tsSum_pathLift, hts]
    norm_num
  rw [rate_eq_formula _ hE hρ, hsum]
  norm_num [channel, Channel.pathLift, physConstants]

/-- The positivity equivalence of the main theorem holds at the witness point with
both hypotheses non-vacuous. -/
lemma rate_pos_iff_instance :
    (0 < rate channel (3 / 2) ↔ 0 < tsSum channel (3 / 2 - channel.threshold)) := by
  have hE : channel.threshold < (3 / 2 : ℝ) := by norm_num [channel]
  have hρ : 0 < channel.density (3 / 2) := by norm_num [channel]
  exact rate_pos_iff channel hE hρ

/-- The main theorem specialized to the witness: the formula branch and the
positivity statement both hold with all hypotheses satisfied. -/
lemma main_theorem_instance :
    rate channel (3 / 2) =
        tsSum channel (3 / 2 - channel.threshold) /
          (channel.constants.h * channel.density (3 / 2)) ∧
      0 < rate channel (3 / 2) := by
  have hE : channel.threshold < (3 / 2 : ℝ) := by norm_num [channel]
  have hρ : 0 < channel.density (3 / 2) := by norm_num [channel]
  refine ⟨?_, rate_at_three_halves_pos⟩
  exact (rrkm_rate_law channel (3 / 2)).2.1 hE hρ

end

end Witness

end RRKM
