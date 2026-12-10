/-
# Memorylessness and uniqueness of exponential decay (card `TH-000139`)

Definitions for the theory that the memoryless survival equation `S (s + t) = S s * S t`
forces an exponential survival function `S t = exp (-(lam * t))`, hence a constant hazard rate.

The chemical carriers are taken from the shared kernel: `ChemLean.Kernel.ConcentrationTrajectory`
is reused for the first-order concentration decay `c t = c₀ * exp (-(k * t))`, and
`ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife` supplies the half-life constant
`log 2 / k`.
-/
import ChemLean.Kernel.Kinetics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace MemFree

open Set
open ChemLean.Kernel

/-- A continuous survival function on `[0, ∞)` with full support, together with the
memoryless (multiplicative) functional equation of the theory card.

`prob_le_one` records that `S t = Pr (T > t)` is a probability, so `S t ≤ 1`.  The card reads
`S` as a survival function and lists no premises, so this reading belongs to the model class;
it is kept as an explicit structure field (and registered in `report.json` under
`premise_gaps`) because it is the only hypothesis needed to pin the *sign* of the decay rate.
`S 0 = 1` is deliberately **not** a field: it is derived from memorylessness and full support
(`MemFree.SurvivalLaw.apply_zero`). -/
structure SurvivalLaw where
  /-- The survival function `S t = Pr (T > t)`. -/
  S : ℝ → ℝ
  /-- Continuity of `S` on `[0, ∞)`. -/
  cont : ContinuousOn S (Ici 0)
  /-- Full support: `S t > 0` for every finite `t ≥ 0`. -/
  pos : ∀ t : ℝ, 0 ≤ t → 0 < S t
  /-- Memorylessness: `S (s + t) = S s * S t` for all `s, t ≥ 0`. -/
  memoryless : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t
  /-- A survival probability is at most one: `S t ≤ 1` for `t ≥ 0`. -/
  prob_le_one : ∀ t : ℝ, 0 ≤ t → S t ≤ 1

namespace SurvivalLaw

variable (L : SurvivalLaw)

/-- `S 0 = 1` follows from memorylessness plus full support; it is not assumed separately. -/
theorem apply_zero : L.S 0 = 1 := by
  have h : L.S 0 = L.S 0 * L.S 0 := by
    simpa using L.memoryless 0 0 le_rfl le_rfl
  have hpos : 0 < L.S 0 := L.pos 0 le_rfl
  have hfac : L.S 0 * (L.S 0 - 1) = 0 := by
    rw [mul_sub, mul_one, ← h]
    ring
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact absurd h0 (ne_of_gt hpos)
  · linarith

/-- Positivity of the survival function on the half-line. -/
theorem apply_pos {t : ℝ} (ht : 0 ≤ t) : 0 < L.S t := L.pos t ht

/-- The survival probability is bounded by one on the half-line. -/
theorem apply_le_one {t : ℝ} (ht : 0 ≤ t) : L.S t ≤ 1 := L.prob_le_one t ht

/-- `S` is non-increasing on `[0, ∞)`: this is what makes the lifetime law a genuine
"ageing" law, and it is exactly the input that forces the rate to be non-negative. -/
theorem apply_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : L.S t ≤ L.S s := by
  have hd : 0 ≤ t - s := by linarith
  have hmem : L.S (s + (t - s)) = L.S s * L.S (t - s) := L.memoryless s (t - s) hs hd
  rw [add_sub_cancel] at hmem
  rw [hmem]
  calc L.S s * L.S (t - s) ≤ L.S s * 1 :=
        mul_le_mul_of_nonneg_left (L.prob_le_one (t - s) hd) (le_of_lt (L.pos s hs))
    _ = L.S s := mul_one _

end SurvivalLaw

/-- The exponential survival function `t ↦ e^{-λ t}`. -/
noncomputable def expSurvival (lam : ℝ) : ℝ → ℝ := fun t => Real.exp (-(lam * t))

/-- The exponential survival function satisfies the memoryless functional equation. -/
theorem expSurvival_add (lam s t : ℝ) :
    expSurvival lam (s + t) = expSurvival lam s * expSurvival lam t := by
  unfold expSurvival
  rw [← Real.exp_add]
  congr 1
  ring

/-- The exponential survival function is continuous. -/
theorem expSurvival_continuous (lam : ℝ) : Continuous (expSurvival lam) := by
  unfold expSurvival
  exact Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)

/-- The exponential survival function is strictly positive. -/
theorem expSurvival_pos (lam t : ℝ) : 0 < expSurvival lam t := Real.exp_pos (-(lam * t))

/-- The exponential survival function starts at one. -/
theorem expSurvival_zero (lam : ℝ) : expSurvival lam 0 = 1 := by
  unfold expSurvival
  simp

/-- For a non-negative rate the exponential survival function is a probability, i.e. `≤ 1`. -/
theorem expSurvival_le_one {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) :
    expSurvival lam t ≤ 1 := by
  unfold expSurvival
  rw [Real.exp_le_one_iff]
  nlinarith

/-- The exponential family as a `SurvivalLaw`: this exhibits the model class as inhabited and
is the canonical witness for every structural assumption of the card. -/
noncomputable def expSurvivalLaw (lam : ℝ) (hlam : 0 ≤ lam) : SurvivalLaw where
  S := expSurvival lam
  cont := (expSurvival_continuous lam).continuousOn
  pos := fun t _ => expSurvival_pos lam t
  memoryless := fun s t _ _ => expSurvival_add lam s t
  prob_le_one := fun t ht => expSurvival_le_one hlam ht

/-- Conditional survival probability `Pr (T > s + t | T > s) = S (s + t) / S s`. -/
noncomputable def residualRatio (L : SurvivalLaw) (s t : ℝ) : ℝ := L.S (s + t) / L.S s

/-- Hazard rate `h t = f t / S t = -S' t / S t` of a lifetime law with survival `S`. -/
noncomputable def hazardRate (S : ℝ → ℝ) (t : ℝ) : ℝ := -(deriv S t) / S t

/-- Density of the exponential law with rate `lam`, i.e. `f t = lam * e^{-λ t}`. -/
noncomputable def expDensity (lam t : ℝ) : ℝ := lam * Real.exp (-(lam * t))

/-- Log-survival `g t = -log (S t)`.  Additivity of `g` is the linearised form of the
memoryless equation `S (s + t) = S s * S t`. -/
noncomputable def logSurvival (L : SurvivalLaw) : ℝ → ℝ := fun t => -Real.log (L.S t)

/-- First-order concentration trajectory `c t = c₀ * exp (-(k * t))`, carried by the shared
kernel type `ChemLean.Kernel.ConcentrationTrajectory`. -/
noncomputable def firstOrderTrajectory (c₀ k : ℝ) : ConcentrationTrajectory where
  conc := fun t => c₀ * Real.exp (-(k * t))
  convention :=
    { symbol := "c(t)"
      unit := "mol/L"
      reference := "first-order decay c(t) = c0 * exp(-k t)" }

/-- Fraction of material surviving an additional time `s` after an elapsed age `t`. -/
noncomputable def remainingFraction (c₀ k : ℝ) (t s : ℝ) : ℝ :=
  (c₀ * Real.exp (-(k * (t + s)))) / (c₀ * Real.exp (-(k * t)))

/-- The surviving fraction read off the kernel trajectory `firstOrderTrajectory`. -/
theorem remainingFraction_eq_trajectory (c₀ k t s : ℝ) :
    remainingFraction c₀ k t s
      = (firstOrderTrajectory c₀ k).conc (t + s) / (firstOrderTrajectory c₀ k).conc t :=
  rfl

end MemFree
