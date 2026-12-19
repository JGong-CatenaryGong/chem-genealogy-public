import Proofs

/-!
# Public relation statements for TH-000209 (left) and TH-000221 (right)

The proved relation is a **conditional composition**: the left finite-mode
fermionic Fock algebra, complexified and equipped with the `ℓ²` norm, is an
admissible electronic space of the right exact-factorization theory.  Under the
explicit bridge premise `ChemRelation.bridgePremise` (the mapped state is
non-nodal) the right theory delivers, on left Fock states, the product
reconstruction, partial normalization, marginal identity and gauge uniqueness;
in return the left algebra supplies two structural facts that the right theory
does not contain: the fermionic exchange sign is the right half-period phase,
and Pauli exclusion produces nodal configurations.
-/

noncomputable section

namespace ChemRelation

/-- **Main relation (conditional composition).**  For every left Fock state `f`
whose complexified image is non-nodal (`hBridge`), and every nonzero reduced
Planck constant `hb` and real phase `S`:

1. the right theory's exact factorization holds on the mapped state
   (`EXF.exact_factorization_at` at `E := ChemRelation.FockC K`);
2. the right marginal density of the mapped state is the left coordinate `ℓ²`
   form `∑ n, f n * f n`, so that the left normalization statements are
   instances of the right marginal identity;
3. the factorization is unique up to the right gauge phase
   (`EXF.factorization_unique_up_to_phase`);
4. exchanging two left creation operators multiplies the mapped state by the
   right phase factor at the half period `θ = π ħ`, and leaves the right
   marginal density unchanged;
5. applying a left creation operator to an already occupied mode yields a nodal
   configuration of the right theory, which has no normalized factorization
   (`FOCK.cre_occupied_vanish` with `EXF.exists_normalized_factorization_iff`). -/
theorem Result {K : ℕ} (hb : ℝ) (hhb : hb ≠ 0)
    (f : FOCK.Fock K) (hBridge : bridgePremise f) (S : ℝ) :
    (let Ψ := ofFock f
     let χ := EXF.nuclearAmplitude hb S Ψ
     let Φ := EXF.conditionalAmplitude χ Ψ
     Ψ = χ • Φ ∧ ‖Φ‖ = 1 ∧ ‖χ‖ ^ 2 = EXF.marginalDensity Ψ) ∧
    EXF.marginalDensity (ofFock f) = ∑ n : FOCK.Occ K, f n * f n ∧
    (∀ (χ' : ℂ) (Φ' : FockC K), χ' ≠ 0 → ofFock f = χ' • Φ' → ‖Φ'‖ = 1 →
        ∃ θ : ℝ, χ' = EXF.phaseFactor hb θ * EXF.nuclearAmplitude hb S (ofFock f) ∧
          Φ' = EXF.phaseFactor hb (-θ) •
            EXF.conditionalAmplitude (EXF.nuclearAmplitude hb S (ofFock f)) (ofFock f)) ∧
    (∀ (i j : Fin K) (g : FOCK.Fock K),
        ofFock (FOCK.cre i (FOCK.cre j g)) =
          EXF.phaseFactor hb (Real.pi * hb) • ofFock (FOCK.cre j (FOCK.cre i g)) ∧
        EXF.marginalDensity (ofFock (FOCK.cre i (FOCK.cre j g))) =
          EXF.marginalDensity (ofFock (FOCK.cre j (FOCK.cre i g)))) ∧
    (∀ (i : Fin K) (n : FOCK.Occ K), n i = true →
        ofFock (FOCK.cre i (FOCK.fockBasis n)) = 0 ∧
        ¬ ∃ (χ' : ℂ) (Φ' : FockC K), χ' ≠ 0 ∧
            ofFock (FOCK.cre i (FOCK.fockBasis n)) = χ' • Φ' ∧ ‖Φ'‖ = 1) :=
  result_core hb hhb f hBridge S

/-- **Family-level composition.**  Reading the left occupation basis as the
right theory's indexed family (`ι := FOCK.Occ K`), the right family theorem
`EXF.exact_factorization` applies without any further hypothesis, because every
basis state is proved non-nodal. -/
theorem familyResult {K : ℕ} (hb : ℝ) (hhb : hb ≠ 0) (S : FOCK.Occ K → ℝ) :
    (∀ n, basisFamily K n =
        EXF.chi hb S (basisFamily K) n • EXF.phi hb S (basisFamily K) n) ∧
    (∀ n, ‖EXF.phi hb S (basisFamily K) n‖ = 1) ∧
    (∀ n, ‖EXF.chi hb S (basisFamily K) n‖ ^ 2 = EXF.marginalDensity (basisFamily K n)) :=
  family_core hb hhb S

/-- **Nonempty concrete witness.**  Two modes, the doubly occupied state
`FOCK.fockBasis FOCK.occFull2`, zero phase and the right theory's own physical
constants `EXF.witnessConstants`.  The two left orderings
`FOCK.witness_cre_order_plus` and `FOCK.witness_cre_order_minus` are mapped to
the same state and to the half-period phase image of that state. -/
theorem witnessResult :
    (let Ψ := ofFock (FOCK.fockBasis FOCK.occFull2)
     let χ := EXF.nuclearAmplitude (EXF.hbar EXF.witnessConstants) 0 Ψ
     let Φ := EXF.conditionalAmplitude χ Ψ
     Ψ = χ • Φ ∧ ‖Φ‖ = 1 ∧ ‖χ‖ ^ 2 = EXF.marginalDensity Ψ) ∧
    EXF.marginalDensity (ofFock (FOCK.fockBasis FOCK.occFull2)) = 1 ∧
    ofFock (FOCK.cre 0 (FOCK.cre 1 (FOCK.vacuumVec 2))) =
      ofFock (FOCK.fockBasis FOCK.occFull2) ∧
    ofFock (FOCK.cre 1 (FOCK.cre 0 (FOCK.vacuumVec 2))) =
      EXF.phaseFactor (EXF.hbar EXF.witnessConstants)
        (Real.pi * EXF.hbar EXF.witnessConstants) •
        ofFock (FOCK.fockBasis FOCK.occFull2) :=
  witnessResult_core

/-- Non-vacuity of the bridge premise: the concrete witness state satisfies it,
and it is a nonzero left Fock state. -/
theorem witness_nonempty :
    bridgePremise (FOCK.fockBasis FOCK.occFull2) ∧
      FOCK.fockBasis FOCK.occFull2 ≠ 0 := by
  refine ⟨witness_bridge, ?_⟩
  exact (bridgePremise_iff (FOCK.fockBasis FOCK.occFull2)).mp witness_bridge

/-- **Compatibility boundary (distinguishability).**  The fermionic exchange
sign is not a gauge transformation of the right theory: the pair
`(χ, -Φ)` produced by the sign action on the state is not the gauge image of
`(χ, Φ)`, since a gauge transformation that fixes `χ ≠ 0` must be the identity.
The sign is a phase action on the electronic state, not on the factorization
pair. -/
theorem exclusion_sign_not_gauge {K : ℕ} (hb : ℝ) (f : FOCK.Fock K)
    (hBridge : bridgePremise f) (S : ℝ) :
    ¬ ∃ u : ℂ, ‖u‖ = 1 ∧
        EXF.nuclearAmplitude hb S (ofFock f) =
          u⁻¹ * EXF.nuclearAmplitude hb S (ofFock f) ∧
        - EXF.conditionalAmplitude (EXF.nuclearAmplitude hb S (ofFock f)) (ofFock f) =
          u • EXF.conditionalAmplitude (EXF.nuclearAmplitude hb S (ofFock f)) (ofFock f) :=
  sign_not_gauge hb f hBridge S

/-- **Compatibility boundary (strict inclusion).**  The right gauge group
strictly contains the fermionic sign group `{1, -1}`; hence the left fixed
ordering convention does not determine the right phase, and the two theories
are not equivalent descriptions of the same ambiguity. -/
theorem exclusion_gauge_group_strictly_larger (hb : ℝ) (hhb : hb ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u ≠ 1 ∧ u ≠ -1 ∧ ∃ θ : ℝ, u = EXF.phaseFactor hb θ :=
  gauge_group_strictly_larger hb hhb

end ChemRelation
