/-
Proof layer of the CCR ↔ HEN relation package (`ChemRelation`).

`Statements.lean` already carries the proofs of the individual relation claims;
this module adds the non-vacuity corollaries and the audit trail that the
submission is checked against.

* `nonempty_witness` — the concrete witness at `ℏ = 2` (left two-level model and
  hydrogenic data `μ = 1/2`, `Z = e = ε₀ = 1`) is inhabited.
* `result_floor` — the composed uncertainty–energy floor, restated as a direct
  projection of `ChemRelation.Result`.
* `result_floor_strict` — the factor-4 strict gap `4E₁ < E₁` as a projection.
* the `#print axioms` lines list the logical dependencies of the main
  declarations; only the three standard principles are expected.
-/
import Statements

namespace ChemRelation

noncomputable section

open scoped ComplexInnerProductSpace ComplexConjugate

/-- Non-vacuity: the concrete witness is inhabited. -/
theorem nonempty_witness :
    HEN.reducedMass 1 1 = 1 / 2 ∧
      HEN.bohrRadius (1 / 2) 1 1 2 = 32 * Real.pi ∧
      groundLevel (1 / 2) 1 1 1 1 2 = -(1 / (256 * Real.pi ^ 2)) :=
  ⟨Result.witness_reducedMass, Result.witness_bohrRadius, Result.witness_groundLevel⟩

/-- The composed uncertainty–energy floor, as a direct projection of
`ChemRelation.Result`. -/
theorem result_floor {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →L[ℂ] H} {ψ : H} {hbar mu me Z e eps0 : ℝ}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hψ : ‖ψ‖ = 1) (hpos : 0 < hbar)
    (hmu : 0 < mu) (hme : 0 < me) (he : 0 < e) (heps : 0 < eps0)
    (hCCR : ⟪CCR.commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    4 * groundLevel mu me Z e eps0 hbar ≤
      CCR.variance B ψ / (2 * mu) - Z * coulombK e eps0 / CCR.stdDev A ψ :=
  Result.uncertainty_energy_floor hA hB hψ hpos hmu hme he heps hCCR

/-- The strict factor-4 gap `4E₁ < E₁`, as a projection of `ChemRelation.Result`. -/
theorem result_floor_strict {mu me Z e eps0 hbar : ℝ} (hmu : 0 < mu) (hme : 0 < me)
    (hZ : Z ≠ 0) (he : 0 < e) (heps : 0 < eps0) (hh : 0 < hbar) :
    4 * groundLevel mu me Z e eps0 hbar < groundLevel mu me Z e eps0 hbar :=
  Result.floor_strictly_below hmu hme hZ he heps hh

/-- The Bohr pair identification `a_μ p_μ = 2·CCR.heisenbergBound ℏ`. -/
theorem result_bohr_pair {mu e eps0 hbar : ℝ} (hmu : 0 < mu) (he : 0 < e)
    (heps : 0 < eps0) (hh : 0 < hbar) :
    HEN.bohrRadius mu e eps0 hbar * bohrMomentum mu e eps0 hbar =
      2 * CCR.heisenbergBound hbar :=
  Result.bohr_product_bound hmu he heps hh

end

end ChemRelation

#print axioms ChemRelation.Result
#print axioms ChemRelation.uncertainty_energy_floor
#print axioms ChemRelation.tradeoff_sub_groundLevel
#print axioms ChemRelation.sharpTradeoff_sub_four_groundLevel
#print axioms ChemRelation.floor_strictly_below
#print axioms ChemRelation.bohrPair_product
#print axioms ChemRelation.witness