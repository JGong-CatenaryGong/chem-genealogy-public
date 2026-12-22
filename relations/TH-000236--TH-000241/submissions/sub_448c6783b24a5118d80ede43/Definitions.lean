/-
  Relation TH-000236 (NCVR: Non-CI Vibronic Relaxation and Franck–Condon-Weighted
  Nonradiative Rates)  <->  TH-000241 (HTVIB: Herzberg–Teller Non-Condon
  Radiative Activation of a Dark State)

  Definitions module: symbol mappings and the two-channel bridge construction
  for the relation `conditionalComposition` (conditional composition).

  Left interface (`NCVR`): weak-coupling golden-rule nonradiative rate
    k_nr = γ |V|² W,   W = ∑_{μ,ν} p_μ |θ_{μν}|² F_{μν}(ΔE) ≥ 0,
  and the fluorescence quantum yield Φ = k_r / (k_r + k_nr), which takes the
  radiative rate `k_r` as an external constant parameter.

  Right interface (`HTVIB`): first-order Herzberg–Teller transition dipole
    μ(Q) = μ₀ + Q • b,   k_r(Q) = C ‖μ(Q)‖²,
  which in the Condon-dark case μ₀ = 0 becomes k_r(Q) = C ‖b‖² Q² and, for a
  zero-mean environment Γ of variance σ², has ensemble mean
    ⟨k_r⟩ = ∫ q, k_r(q) dμ_Γ = C ‖b‖² σ².

  The relation compares the two accepted artifacts inside the following
  candidate space: one species / one excited state carrying the two decay
  channels simultaneously, with one shared electronic model `M` (constants
  `C, μ₀, b`) and one shared nonradiative parameter pair `(γ, V)`, in the
  mean-field two-channel composition where the radiative input of the left
  yield formula is the right ensemble-mean radiative rate.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open NCVR HTVIB
open MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Symbol mapping SM1 — Condon-dark rate template.**
In the Condon-dark case, the right interface's first-order radiative rate is
an instance of the left interface's golden-rule rate template
`γ |V|² W` at `γ := C`, `V := ‖b‖`, `W := Q²`:
`k_r(Q) = C ‖b‖² Q² = NCVR.nonradiativeRate C ‖b‖ (Q²)`. -/
theorem radiativeRate_eq_template (M : HTVIB.Model E) (h : M.mu0 = 0) (Q : ℝ) :
    M.radiativeRate Q = NCVR.nonradiativeRate M.C ‖M.b‖ (Q ^ 2) := by
  rw [HTVIB.rate_of_condonDark M h Q]
  unfold NCVR.nonradiativeRate NCVR.absSq
  ring

/-- **Symbol mapping SM2 — ensemble mean radiative rate.**
The right-side ensemble mean radiative rate of an environment `Γ`:
`meanRadiativeRate M Γ = ∫ q, M.radiativeRate q ∂Γ.μ`. -/
def meanRadiativeRate (M : HTVIB.Model E) (Γ : HTVIB.Environment) : ℝ :=
  ∫ q, M.radiativeRate q ∂Γ.μ

/-- **Bridge premise BP1 — radiative-input alignment (convention).**
The radiative rate `kr` inserted into the left yield formula
`NCVR.quantumYield kr knr` is identified with the right ensemble-mean
first-order radiative rate `meanRadiativeRate M Γ` of the same environment. -/
def radiativeInputEq (M : HTVIB.Model E) (Γ : HTVIB.Environment) (kr : ℝ) : Prop :=
  kr = meanRadiativeRate M Γ

/-- **Bridge premise BP1 bundled for a solvent/aggregate pair.**
Both environments feed the left yield formula through their right-side
ensemble-mean radiative rates. -/
def bridgePremise (M : HTVIB.Model E) (Γsol Γagg : HTVIB.Environment)
    (kr_sol kr_agg : ℝ) : Prop :=
  radiativeInputEq M Γsol kr_sol ∧ radiativeInputEq M Γagg kr_agg

/-- **Bridge construction — composed two-channel quantum yield.**
Left's fluorescence quantum-yield formula `Φ = k_r / (k_r + k_nr)` evaluated at
an aligned radiative input `kr` and the left golden-rule nonradiative rate
`k_nr = γ |V|² W`.  This is the mean-field composition convention BP1/BP2; it
is not an additional chemical species and assumes no microscopic aggregation
model. -/
def composedYield (kr gamma V W : ℝ) : ℝ :=
  NCVR.quantumYield kr (NCVR.nonradiativeRate gamma V W)

end

end ChemRelation