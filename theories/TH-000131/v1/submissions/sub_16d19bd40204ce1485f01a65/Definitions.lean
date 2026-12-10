import Mathlib.Analysis.SpecialFunctions.Exp
import ChemLean.Kernel.Stoichiometry

/-!
# Gillespie direct method: next-reaction statistics

The card's objects, at a fixed state `x` with finitely many reaction channels `ι`:

* `totalRate a = A = ∑ᵣ aᵣ` — the summed propensity;
* `survival a t = ∏ᵣ e^{-aᵣ t}` — the survival function `Pr(T > t)` of the minimum
  `T = minᵣ Tᵣ` of independent exponential clocks;
* `channelWeight a j = aⱼ / A` — the probability that channel `j` gives the minimum;
* `channelDensity a j t = aⱼ e^{-aⱼ t} ∏_{i≠j} e^{-aᵢ t}` — the joint density of
  "channel `j` fires at time `t`";
* `jump S x = x + ν` — the state update by the stoichiometric change vector,
  reusing the kernel's `ReactionStoichiometry`.

Everything is stated for a finite channel index type `ι`; the state space and the
stoichiometric vectors are those of the kernel module, so no new physical
conventions are introduced here.
-/

namespace GILLESPIE

open scoped BigOperators

variable {ι : Type*}

/-- Total propensity `A = ∑ᵣ aᵣ(x)` of the competing channels. -/
noncomputable def totalRate [Fintype ι] (a : ι → ℝ) : ℝ := ∑ i, a i

/-- Survival function of the minimum waiting time, `Pr(T > t) = ∏ᵣ e^{-aᵣ t}`. -/
noncomputable def survival [Fintype ι] (a : ι → ℝ) (t : ℝ) : ℝ :=
  ∏ i, Real.exp (-(a i * t))

/-- Channel weight `aⱼ / A`, the direct method's selection probability. -/
noncomputable def channelWeight [Fintype ι] (a : ι → ℝ) (j : ι) : ℝ := a j / totalRate a

/-- Joint density of "channel `j` fires at time `t`":
`aⱼ e^{-aⱼ t} ∏_{i≠j} e^{-aᵢ t}`. -/
noncomputable def channelDensity [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (j : ι) (t : ℝ) : ℝ :=
  a j * Real.exp (-(a j * t)) * ∏ i ∈ (Finset.univ.erase j), Real.exp (-(a i * t))

/-- State update `x ↦ x + ν` by the stoichiometric change vector of the kernel's
`ReactionStoichiometry`. -/
def jump {Species : Type*} (S : ChemLean.Kernel.ReactionStoichiometry Species)
    (x : Species → ℝ) : Species → ℝ := fun i => x i + S.coeff i

end GILLESPIE
