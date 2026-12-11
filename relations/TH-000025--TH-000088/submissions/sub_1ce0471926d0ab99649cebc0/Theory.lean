import Definitions
import Proofs
import Statements

/-!
# Bridge EINSTEIN ⟷ TRK: theory layer

Summary of the relation established by this package.

* **Relation kind:** conditional composition.  The two theories are neither equivalent nor
  one an implication of the other; they compose once the Einstein coefficients are read
  off the signed oscillator strengths through the explicit sign convention B1.
* **Content of the composition:** Einstein's degeneracy-weighted detailed balance
  `g1 * B12 = g2 * B21` holds for the induced coefficients exactly when the two levels are
  equally degenerate.  The proof uses only (i) the right theory's definition of the
  oscillator strength, (ii) real hermiticity of the position matrix, which makes the two
  signed strengths opposite, and (iii) the left theory's theorem that its absorption
  coefficient equals `B12` precisely under detailed balance.
* **Discharge of the nonvanishing premise:** on two levels the right theory's sum rule
  forces `f_{1,0} = 1`, so a nonvanishing strength is a consequence of that theory's own
  `CanonicalCommutator` premise (an open premise gap of the right package, carried over
  here as a bridge premise).
* **What is *not* claimed:** no statement about spontaneous emission `A21`, no radiation
  field, no spectroscopy or line-strength interpretation, no infinite basis, and no claim
  that either theory implies the other outside the bridge premises.
-/

namespace ChemRelation

open ChemLean.Kernel

/-- **Theory summary.**  Under the bridge premises B1–B4 the composed statement holds,
and the nonvanishing-strength premise B3 may equivalently be replaced by the right
theory's sum-rule premise at the initial level.

理论概要：在桥前提 B1–B4 下复合声明成立；且非零振子强度前提 B3 可等价地由右理论在初始能级上的
求和定则前提替换。 -/
theorem theory_summary (c me hbarSq : ℝ) (E : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ)
    (g1 g2 : ℝ) (hx : HermitianPosition x) (hc : c ≠ 0)
    (hdeg : NonzeroDegeneracies g1 g2)
    (hcanon : TRK.CanonicalCommutator me hbarSq E x 0) (hme : me ≠ 0) (hh : hbarSq ≠ 0) :
    (Einstein.detailedBalance g1 g2 (absorptionStrength c me hbarSq E x)
        (emissionStrength c me hbarSq E x) ↔ g1 = g2) ∧
      TRK.oscillatorStrength me hbarSq E x 1 0 = 1 := by
  refine ⟨?_, strength_eq_one_of_sum_rule hme hh hcanon⟩
  exact (Result_proof c me hbarSq E x g1 g2 hx hc
    (nonvanishingStrength_of_sum_rule hme hh hcanon) hdeg).1

/-- The composed equivalence is exactly the equality of degeneracies, and the card's
absorption coefficient reduces to the induced absorption coefficient under it.

复合等价恰为简并度相等，且在该条件下卡片吸收系数化为诱导吸收系数。 -/
theorem theory_detail (c me hbarSq : ℝ) (E : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ)
    (g1 g2 : ℝ) (hx : HermitianPosition x) (hc : c ≠ 0)
    (hf : NonvanishingStrength me hbarSq E x) (hdeg : NonzeroDegeneracies g1 g2) :
    (Einstein.absorptionCoefficient g1 g2 (emissionStrength c me hbarSq E x)
        = absorptionStrength c me hbarSq E x) ↔ g1 = g2 :=
  (Result_proof c me hbarSq E x g1 g2 hx hc hf hdeg).2

end ChemRelation
