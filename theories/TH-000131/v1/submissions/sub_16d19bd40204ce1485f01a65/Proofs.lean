import Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Proofs: exact next-reaction statistics of the Gillespie direct method

* `survival_closed_form` — the minimum of independent exponentials is exponential
  with the summed rate: `∏ᵣ e^{-aᵣ t} = e^{-A t}`.
* `hazard_rate` — the derivative of the survival function is `-A · S(t)`, i.e. the
  constant hazard `A`.
* `weights_sum_one` — the channel weights `aⱼ/A` form a probability vector.
* `channel_density_eq` — the joint density factorises as `aⱼ e^{-A t}`, so
  `Pr(channel j | T = t) = aⱼ/A` independently of `t` (independence of `T` and `j`).
* `channel_integral` — integrating the joint density gives `aⱼ/A`.
* `absorbing_no_reaction` — `A = 0` forces every propensity to vanish.
-/

namespace GILLESPIE

open scoped BigOperators
open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The summed propensity of a nonempty family of positive channels is positive. -/
theorem totalRate_pos (a : ι → ℝ) [Nonempty ι] (hpos : ∀ i, 0 < a i) : 0 < totalRate a := by
  unfold totalRate
  exact Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty

/-- The minimum of independent exponentials is exponential with the summed rate. -/
theorem survival_closed_form (a : ι → ℝ) (t : ℝ) :
    survival a t = Real.exp (-(totalRate a * t)) := by
  have harg : -(totalRate a * t) = ∑ i, -(a i * t) := by
    unfold totalRate
    rw [Finset.sum_neg_distrib, Finset.sum_mul]
  unfold survival
  rw [harg, Real.exp_sum]

/-- The survival function solves `S' = -A S`, so the hazard rate is the summed propensity. -/
theorem hazard_rate (a : ι → ℝ) (t : ℝ) :
    HasDerivAt (survival a) (-(totalRate a) * survival a t) t := by
  have hfun : survival a = fun s : ℝ => Real.exp (-(totalRate a * s)) :=
    funext (fun s => survival_closed_form a s)
  have hderiv : HasDerivAt (fun s : ℝ => Real.exp (-(totalRate a * s)))
      (-(totalRate a) * Real.exp (-(totalRate a * t))) t := by
    have hinner : HasDerivAt (fun s : ℝ => -(totalRate a * s)) (-(totalRate a)) t := by
      have h := (hasDerivAt_id (x := t)).const_mul (totalRate a)
      have h' : HasDerivAt (fun s : ℝ => totalRate a * s) (totalRate a) t := by
        simpa using h
      convert h'.neg using 1
    have h2 := hinner.exp
    simpa [mul_comm] using h2
  rw [hfun]
  simpa using hderiv

/-- The channel weights `aⱼ/A` sum to one. -/
theorem weights_sum_one (a : ι → ℝ) [Nonempty ι] (hpos : ∀ i, 0 < a i) :
    ∑ j, channelWeight a j = 1 := by
  unfold channelWeight
  rw [← Finset.sum_div, ← totalRate]
  exact div_self (ne_of_gt (totalRate_pos a hpos))

/-- The propensity sum over the channels other than `j` is `A - aⱼ`. -/
theorem sum_erase_eq (a : ι → ℝ) (j : ι) :
    ∑ i ∈ Finset.univ.erase j, a i = totalRate a - a j := by
  unfold totalRate
  exact Finset.sum_erase_eq_sub (Finset.mem_univ j)

/-- The joint density of "channel `j` fires at time `t`" is `aⱼ e^{-A t}`. -/
theorem channel_density_eq (a : ι → ℝ) (j : ι) (t : ℝ) :
    channelDensity a j t = a j * Real.exp (-(totalRate a * t)) := by
  have hprod : ∏ i ∈ Finset.univ.erase j, Real.exp (-(a i * t))
      = Real.exp (-((totalRate a - a j) * t)) := by
    have harg : -((totalRate a - a j) * t) = ∑ i ∈ Finset.univ.erase j, -(a i * t) := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, sum_erase_eq a j]
    rw [harg, Real.exp_sum]
  have hexp : Real.exp (-(a j * t)) * Real.exp (-((totalRate a - a j) * t))
      = Real.exp (-(totalRate a * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold channelDensity
  rw [hprod, mul_assoc, hexp]

/-- The probability that channel `j` gives the minimum is `aⱼ/A`. -/
theorem channel_integral (a : ι → ℝ) [Nonempty ι] (hpos : ∀ i, 0 < a i) (j : ι) :
    ∫ t in Set.Ioi (0 : ℝ), channelDensity a j t = channelWeight a j := by
  have hA : 0 < totalRate a := totalRate_pos a hpos
  have hcongr : (fun t : ℝ => channelDensity a j t)
      = fun t : ℝ => a j * Real.exp (-(totalRate a) * t) := by
    funext t
    rw [channel_density_eq]
    congr 2
    ring
  rw [hcongr, integral_const_mul,
    integral_exp_mul_Ioi (by linarith : -(totalRate a) < 0) 0]
  unfold channelWeight
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- Absorbing states (`A = 0`) admit no reaction at all. -/
theorem absorbing_no_reaction (a : ι → ℝ) (hnonneg : ∀ i, 0 ≤ a i)
    (h : totalRate a = 0) : ∀ i, a i = 0 := by
  unfold totalRate at h
  intro i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnonneg k)).mp h i (Finset.mem_univ i)

/-- The state update adds the stoichiometric change vector of the fired channel. -/
theorem jump_species {Species : Type*}
    (S : ChemLean.Kernel.ReactionStoichiometry Species) (x : Species → ℝ) (i : Species) :
    jump S x i = x i + S.coeff i := rfl

/-- **Main statement.** At a fixed state with positive propensities, the direct
method's two-stage sampling is exact: the waiting time is exponential with rate
`A`, the channel is chosen with probability `aⱼ/A`, the joint density factorises
(so time and channel are independent), and the integral of the joint density is
the channel weight. -/
theorem exact_next_reaction (a : ι → ℝ) [Nonempty ι] (hpos : ∀ i, 0 < a i) (j : ι) :
    (∀ t, survival a t = Real.exp (-(totalRate a * t))) ∧
    (∀ t, HasDerivAt (survival a) (-(totalRate a) * survival a t) t) ∧
    (∑ k, channelWeight a k = 1) ∧
    (∀ t, channelDensity a j t =
      channelWeight a j * (totalRate a * Real.exp (-(totalRate a * t)))) ∧
    (∫ t in Set.Ioi (0 : ℝ), channelDensity a j t = channelWeight a j) := by
  refine ⟨survival_closed_form a, hazard_rate a, weights_sum_one a hpos, ?_,
    channel_integral a hpos j⟩
  intro t
  rw [channel_density_eq, channelWeight]
  have hA : totalRate a ≠ 0 := ne_of_gt (totalRate_pos a hpos)
  field_simp

/-- Two-channel example with propensities `(3, 1)`. -/
def a2 : Fin 2 → ℝ := ![3, 1]

/-- Weights of the `(3, 1)` example: `3/4` and `1/4`. -/
theorem witness_weights : channelWeight a2 0 = 3 / 4 ∧ channelWeight a2 1 = 1 / 4 := by
  have hA : totalRate a2 = 4 := by norm_num [a2, totalRate, Fin.sum_univ_two]
  constructor
  · unfold channelWeight
    rw [hA]
    norm_num [a2]
  · unfold channelWeight
    rw [hA]
    norm_num [a2]

/-- Joint density of the `(3, 1)` example: `3 e^{-4t}` for channel `0`. -/
theorem witness_density (t : ℝ) : channelDensity a2 0 t = 3 * Real.exp (-(4 * t)) := by
  rw [channel_density_eq]
  have hA : totalRate a2 = 4 := by norm_num [a2, totalRate, Fin.sum_univ_two]
  have h0 : a2 0 = 3 := by norm_num [a2]
  rw [hA, h0]

end GILLESPIE
