/-
  Main relation declaration, boundary/exclusion lemmas, and a nonempty concrete
  witness.

  Explored pair:
    Left  TH-000213 Kato electron–nuclear and electron–electron cusp conditions
    Right TH-000218 exact Kohn–Sham ionization-potential theorem and piecewise linearity

  The analysis is recorded as `not_established`: within the declared candidate
  space there is no shared formal declaration, observable, or sourced bridge
  connecting the local radial coalescence profile to the fractional-electron
  energy function. `ChemRelation.Result` records the non-vacuous formal facts
  supporting that assessment, including refutation of the strongest direct
  definitional reading (`ProfileAsEnergy`) by concrete witnesses.
-/
import Proofs

namespace ChemRelation

open ChemLean.KATO ChemLean.KSIPT

/--
Formal summary of the relation exploration. It asserts, with concrete
witnesses:

1. the left electron–nuclear cusp law holds for an explicit left channel;
2. the right exact-KS package holds for the explicit `linearModel`, including
   its HOMO/ionization and continuity consequences;
3. the candidate direct reading of a radial profile as a right energy curve
   fails for a concrete left channel (`exclusion_profile_as_energy_fails`);
4. a left channel and a right model coexist non-vacuously.

This declaration does not assert a cross-theory equivalence or implication.
-/
def ResultStatement : Prop :=
  (∃ c : CoulombRadialChannel, IsElectronNuclear c 1 ∧
      deriv c.radialProfile 0 = (-1 : ℝ) * c.radialProfile 0) ∧
    (∃ S : ExactKSModel, (∀ M : ℤ, ExactKSModel.IntervalAdmissible S M) ∧
      Continuous S.energy ∧
      (∀ N : ℤ, S.GroundState N → S.GroundState (N - 1) →
        -S.homoEnergy N =
          S.energy ((N - 1 : ℤ) : ℝ) - S.energy (N : ℝ) ∧
        0 < S.ionizationEnergy N)) ∧
    (∃ c : CoulombRadialChannel, IsElectronNuclear c 1 ∧
      ¬ UnitIntervalAffine (ProfileAsEnergy c)) ∧
    (∃ (c : CoulombRadialChannel) (S : ExactKSModel),
      IsElectronNuclear c 1 ∧
      (∀ M : ℤ, ExactKSModel.IntervalAdmissible S M) ∧
      deriv c.radialProfile 0 = (-1 : ℝ) * c.radialProfile 0 ∧
      Continuous S.energy)

/-- Proof of the formal exploration summary. -/
theorem Result : ResultStatement := by
  have hw := witness_coexisting_instances
  rcases hw with ⟨c, S, hc, hcusp, hSall, hScont, hSion⟩
  refine ⟨⟨c, hc, hcusp⟩, ⟨S, hSall, hScont, hSion⟩,
    exclusion_profile_as_energy_fails, ⟨c, S, hc, hSall, hcusp, hScont⟩⟩

/-- Boundary/exclusion point (direct map): the direct reading `profile = energy`
cannot satisfy the right `M=0` affine law universally. -/
theorem exclusion_direct_map_not_affine :
    ¬ ∀ c : CoulombRadialChannel, UnitIntervalAffine (ProfileAsEnergy c) := by
  intro h
  rcases exclusion_profile_as_energy_fails with ⟨c, _hc, hnot⟩
  exact hnot (h c)

/-- Boundary/exclusion point (reverse map): the concrete right linear energy
curve cannot be used as a left radial channel satisfying the singular balance. -/
theorem exclusion_reverse_map_not_cusp :
    ¬ ∃ (ℓ : ℕ) (μ q : ℝ), 0 < μ ∧
      ((ℓ : ℝ) + 1) * deriv (ExactKSModel.linearModel.energy) 0 =
        μ * q * ExactKSModel.linearModel.energy 0 :=
  exclusion_linearEnergy_not_cusp_balance

/-- Nonempty concrete witness theorem, re-exported at the relation layer. -/
theorem witness_pair :
    ∃ (c : CoulombRadialChannel) (S : ExactKSModel),
      IsElectronNuclear c 1 ∧
      deriv c.radialProfile 0 = (-1 : ℝ) * c.radialProfile 0 ∧
      (∀ M : ℤ, ExactKSModel.IntervalAdmissible S M) ∧
      Continuous S.energy := by
  rcases witness_coexisting_instances with ⟨c, S, hc, hcusp, hSall, hScont, _⟩
  exact ⟨c, S, hc, hcusp, hSall, hScont⟩

end ChemRelation
