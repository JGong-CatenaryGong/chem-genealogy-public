import Proofs
import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Statement-level form of the relation

The relation between the right card (Hellmann–Feynman, TH-000076) and the left
card (Landau–Zener, TH-000008) established here is a **conditional composition**:

* the Hellmann–Feynman identity, instantiated on the instantaneous Landau–Zener
  two-level Hamiltonian, produces the eigenvalue derivative `dE₊/dλ = λ/(4E₊)`;
* the adiabatic gap of that Hamiltonian has the minimal value `Δ_min = 2|V|` at
  the crossing, so the Landau–Zener exponent rewrites as `Ξ = π Δ_min²/(2ℏ|α|)`;
* the identity itself does not determine the transition probability: it is blind
  to the sweep slope `α`, whereas the Landau–Zener survival probability depends
  on `α` (witness `lz_survival_depends_on_slope`).

The transition law `P_dia = exp(-Ξ)` therefore remains the left card's own
asymptotic premise (its A5 gap); it is not derived from Hellmann–Feynman.
-/

namespace ChemRelation

noncomputable section

/-- Statement form of the Hellmann–Feynman identity on the Landau–Zener
Hamiltonian: normalized matrix element equals the eigenvalue derivative. -/
theorem hf_identity_statement (lam V : ℝ) (hV : V ≠ 0) :
    hfExpectation lam V = deriv (fun l => Eplus l V) lam :=
  hf_two_level lam V hV

/-- Statement form: the minimal adiabatic gap is attained at the crossing. -/
theorem minimal_gap_statement (V : ℝ) : adiabaticGap 0 V = minimalGap V :=
  minimalGap_eq V

/-- Statement form: the Landau–Zener exponent in gap variables. -/
theorem exponent_gap_statement (hbar alpha V : ℝ) (hh : hbar ≠ 0) (ha : alpha ≠ 0) :
    exponentOfGap (minimalGap V) hbar alpha = 2 * Real.pi * V ^ 2 / (hbar * |alpha|) :=
  lz_exponent_via_gap hbar alpha V hh ha

/-- Statement form of the discriminating witness. -/
theorem slope_witness_statement :
    Real.exp (-(2 * Real.pi)) ≠ Real.exp (-(Real.pi)) :=
  lz_survival_depends_on_slope

/-- **The relation as one package.** The Hellmann–Feynman content on the
Landau–Zener Hamiltonian, the minimal-gap rewrite of the Landau–Zener exponent,
and the failure of Hellmann–Feynman to fix the survival probability. -/
theorem Result :
    (∀ (lam V : ℝ), V ≠ 0 → hfExpectation lam V = deriv (fun l => Eplus l V) lam) ∧
    (∀ V : ℝ, adiabaticGap 0 V = minimalGap V) ∧
    (∀ (hbar alpha V : ℝ), hbar ≠ 0 → alpha ≠ 0 →
      exponentOfGap (minimalGap V) hbar alpha = 2 * Real.pi * V ^ 2 / (hbar * |alpha|)) ∧
    (Real.exp (-(2 * Real.pi)) ≠ Real.exp (-(Real.pi))) :=
  ⟨fun lam V hV => hf_two_level lam V hV,
   fun V => minimal_gap_statement V,
   fun hbar alpha V hh ha => exponent_gap_statement hbar alpha V hh ha,
   slope_witness_statement⟩

/-- **Concrete witness at `V = 1`, `ℏ = 2`, `α = 1`.** The eigenvalue
derivative is `1/(4E₊)`, the Landau–Zener exponent built from the minimal gap
equals `π`, and the survival probabilities at slopes `α = 1` and `α = 2` differ. -/
theorem concrete_witness :
    deriv (fun l => Eplus l 1) 1 = 1 / (4 * Eplus 1 1) ∧
    exponentOfGap (minimalGap 1) 2 1 = Real.pi ∧
    Real.exp (-(Real.pi)) ≠ Real.exp (-(2 * Real.pi)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact deriv_Eplus (by norm_num) 1
  · have h := exponent_gap_statement 2 1 1 (by norm_num) (by norm_num)
    simpa using h
  · exact Ne.symm slope_witness_statement

end

end ChemRelation
