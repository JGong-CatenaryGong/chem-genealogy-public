/-
  ChemLean relation task — entry module.

  LEFT  endpoint: TH-000088 v3, Thomas–Reiche–Kuhn oscillator-strength sum rule
                  (`∑ₖ f k n = 1` from `⟨n|[x,[H,x]]|n⟩ = ℏ²/mₑ`).
  RIGHT endpoint: TH-000098 v3, fluorescence anisotropy and the Perrin
                  rotational-diffusion relation
                  (`r̄ = r₀/(1 + τ/θ)`, `r₀ = (3cos²β − 1)/5`).

  Relation verdict: `conditionalComposition`, status `proved`.

  Candidate space: the class `ChemRelation.TwoLevelEmitter` of one two-level
  fluorophore read simultaneously through both interfaces — the left data
  `(mₑ, ℏ², E, x)` supply the transition-dipole magnitude and the sum rule, the
  right data `(β, τ, θ, I₀)` supply the orientation and the rotational
  depolarisation — under the symbol mappings of `Definitions.lean` and the
  bridge premises `ChemRelation.ParallelDipoles` (BP1, `β = 0`) and
  `ChemRelation.SharedRelaxation` (BP2, the same `τ, θ, I₀`).

  Inside that space the two laws compose into a joint prediction on one and the
  same emitter: `∑ₖ f k 0 = 1`, `f 1 0 = 1`, `r₀ = 2/5`,
  `r̄ = (2/5)/(1 + τ/θ)`, with `0 < r̄ ≤ 2/5` and `r̄ → 2/5` as `θ → ∞`.  The
  composition is strictly conditional: with the bridge dropped neither law
  determines the other (`ChemRelation.bridgeNecessary`,
  `ChemRelation.anisotropyBlindToSumRule`), so no implication, model
  equivalence or result equivalence is claimed.  The concrete witness
  `ChemRelation.combinedWitness` shows that the two packages' canonical
  numerical witnesses are realised by one emitter (`trkSum = 1`, `r₀ = 2/5`,
  `r̄ = 8/25`), so the composition is not an artefact of an empty premise set.

  Primary declaration: `ChemRelation.Result` (proved in `Proofs.lean`).
-/
import Statements
import Proofs
