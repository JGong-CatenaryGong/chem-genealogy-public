import Definitions
import Proofs
import Statements

/-!
# Bridge SB ⟷ FANO: theory summary

The two formalised theories are joined by a *conditional composition*, not by an implication:
the Strickler–Berg rate consumes the emission shape as an input, and the Fano model supplies
exactly such a shape (bridge premise B1). Under that bridge, a component sitting at the Fano
interference zero `ε = -q` (B2) carries zero weight, and then the Strickler–Berg inverse-cube
average and the band rate collapse to the surviving component (B3). The composition is exact,
has a concrete witness, and also exposes two incompatibilities: a band concentrated at the
`q = 0` antiresonance has no admissible normalized shape, and the Fano shape is never the
constant-moment shape that the left theory's band identity needs.
-/

namespace ChemRelation

open ChemLean.Kernel

/-- **Theory summary.** Under the Fano-shaped-band bridge, a component at the interference
zero is removed exactly from the Strickler–Berg average and from the Strickler–Berg band rate.

**理论总结。** 在 Fano 形谱带桥接下，位于干涉零点的分量被精确地从 Strickler–Berg 平均与带速率中移除。 -/
theorem theory_summary (kappa n gl gu D q : ℝ) (nu eps bandInt : Fin 2 → ℝ)
    (hzero : eps 1 = -q) (hne : fanoShape D q eps 0 ≠ 0) :
    SB.avgInvCube nu (fanoShape D q eps) = SB.singleLineAvg (nu 0) ∧
      SB.bandRate kappa n gl gu nu (fanoShape D q eps) bandInt
        = SB.lineRate kappa n gl gu (SB.integratedAbsorption bandInt) (nu 0) :=
  Result_proof kappa n gl gu D q nu eps bandInt hzero hne

end ChemRelation
