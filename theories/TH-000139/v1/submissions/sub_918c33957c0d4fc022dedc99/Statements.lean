import Definitions

/-!
# Statement forms for the memorylessness theory (card `TH-000139`)

Each `Prop` below is the Lean rendering of one sentence of the theory card; the proofs live in
`Proofs/`.  Every hypothesis of the card that is *not* derivable from the others — continuity
on `[0, ∞)`, full support, and membership in the probability range (`S t ≤ 1`) — is kept in the
`SurvivalLaw` structure and projected back out by the unpacking lemmas in `Proofs/Basic.lean`,
so no assumption is hidden behind the type.
-/

namespace MemFree

/-- Card: the survival function is exponential, and the rate `lam ≥ 0` is **unique**. -/
def UniquenessStatement (L : SurvivalLaw) : Prop :=
  ∃! lam : ℝ, 0 ≤ lam ∧ ∀ t : ℝ, 0 ≤ t → L.S t = expSurvival lam t

/-- Card: for the exponential law the hazard rate `f t / S t = -S' t / S t` is the constant
`lam`, both expressed through the density and through the derivative of the survival
function. -/
def ConstantHazardStatement (lam : ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → hazardRate (expSurvival lam) t = lam) ∧
    (∀ t : ℝ, expDensity lam t / expSurvival lam t = lam)

/-- Card: `lam = 0` corresponds to an *improper* infinite lifetime rather than a probability
law; the proper regime is the complementary case `S t₀ < 1` at some `t₀ > 0`. -/
def ProperLifetimeStatement (L : SurvivalLaw) : Prop :=
  ∃ t₀ : ℝ, 0 < t₀ ∧ L.S t₀ < 1

/-- Card: memorylessness is equivalent to `Pr (T > s + t | T > s) = Pr (T > t)` for all
`s, t ≥ 0`, i.e. to the conditional survival ratio being independent of the age `s`. -/
def ResidualRatioStatement (L : SurvivalLaw) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → residualRatio L s t = L.S t

/-- Non-vacuity witness for the theory: the exponential family inhabits the model class, the
rate is genuinely identified (distinct rates give distinct laws), and the degenerate member
`lam = 0` really is a member (so excluding it is a substantive constraint). -/
def NontrivialityStatement : Prop :=
  (∃ L : SurvivalLaw, L.S 1 = Real.exp (-1)) ∧
    Function.Injective expSurvival ∧
      ((expSurvivalLaw 0 le_rfl).S 5 = 1 ∧ hazardRate (expSurvival 0) 3 = 0)

end MemFree
