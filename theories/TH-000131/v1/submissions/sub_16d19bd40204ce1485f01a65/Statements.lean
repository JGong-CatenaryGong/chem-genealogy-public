import Proofs

/-!
# Statements: the card's claims, restated against the proofs

Each declaration below is the Theory Card statement (in the card's own wording)
realised on the objects of `Definitions.lean` and proved in `Proofs.lean`.
-/

namespace GILLESPIE

open scoped BigOperators
open MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Card: `T = minᵣ Tᵣ ∼ Exp(A)`, i.e. `Pr(T > t) = e^{-At}`. -/
theorem card_waiting_time_exponential (a : ι → ℝ) (t : ℝ) :
    survival a t = Real.exp (-(totalRate a * t)) :=
  survival_closed_form a t

/-- Card: the hazard of the waiting time is the summed propensity `A`. -/
theorem card_hazard_rate (a : ι → ℝ) (t : ℝ) :
    HasDerivAt (survival a) (-(totalRate a) * survival a t) t :=
  hazard_rate a t

/-- Card: `Pr(Tⱼ = T) = aⱼ/A`, so the channel weights form a probability vector. -/
theorem card_channel_weights (a : ι → ℝ) [Nonempty ι] (hpos : ∀ i, 0 < a i) :
    ∑ j, channelWeight a j = 1 :=
  weights_sum_one a hpos

/-- Card: the selected channel is `j` with probability `aⱼ/A`, independent of `T`. -/
theorem card_channel_probability (a : ι → ℝ) [Nonempty ι] (hpos : ∀ i, 0 < a i) (j : ι) :
    ∫ t in Set.Ioi (0 : ℝ), channelDensity a j t = channelWeight a j :=
  channel_integral a hpos j

/-- Card: the state update is `x ↦ x + νⱼ`. -/
theorem card_state_update {Species : Type*}
    (S : ChemLean.Kernel.ReactionStoichiometry Species) (x : Species → ℝ) (i : Species) :
    jump S x i = x i + S.coeff i :=
  jump_species S x i

/-- Card: absorbing states (`A = 0`) produce no further reaction. -/
theorem card_absorbing (a : ι → ℝ) (hnonneg : ∀ i, 0 ≤ a i) (h : totalRate a = 0) :
    ∀ i, a i = 0 :=
  absorbing_no_reaction a hnonneg h

/-- Card (assembled): the direct method's two-stage sampling is exact. -/
theorem card_direct_method_exact (a : ι → ℝ) [Nonempty ι] (hpos : ∀ i, 0 < a i) (j : ι) :
    (∀ t, survival a t = Real.exp (-(totalRate a * t))) ∧
    (∀ t, HasDerivAt (survival a) (-(totalRate a) * survival a t) t) ∧
    (∑ k, channelWeight a k = 1) ∧
    (∀ t, channelDensity a j t =
      channelWeight a j * (totalRate a * Real.exp (-(totalRate a * t)))) ∧
    (∫ t in Set.Ioi (0 : ℝ), channelDensity a j t = channelWeight a j) :=
  exact_next_reaction a hpos j

end GILLESPIE
