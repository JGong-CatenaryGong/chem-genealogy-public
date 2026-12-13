/-
  ChemLean relation task — statements.

  Main declaration: `ChemRelation.Result` (proved in `Proofs.lean`), whose body
  is `ChemRelation.ResultStatement`.

  Candidate space (declared in full in `manifest.json` / `report.json`): the
  class `ChemRelation.TwoLevelEmitter` of a single two-level fluorophore read
  simultaneously through the left (TRK) and the right (Perrin) interface, with
  the symbol mappings of `Definitions.lean`, under the two bridge premises
  `ChemRelation.ParallelDipoles` (BP1, `β = 0`) and
  `ChemRelation.SharedRelaxation` (BP2, the same `τ, θ, I₀`).

  Inside that space the statements record:

  * `CanonicalEquivalence` — on the left side the sum rule is *equivalent* to its
    own canonical-commutator premise (the finite model adds no information
    beyond the premise);
  * `LineSaturates` — in a saturated two-level model the whole strength sits on
    the single `0 → 1` line;
  * `ComposedPrediction` / `ComposedBound` — under both bridge premises the two
    laws hold of one and the same emitter, giving the joint prediction
    `r̄ = (2/5)/(1 + τ/θ)` with `0 < r̄ ≤ 2/5`;
  * `RigidLimit` — as `θ → ∞` the composed anisotropy tends to the rigid value
    `r₀ = 2/5`;
  * `BridgeNecessary` / `AnisotropyBlindToSumRule` — neither law determines the
    other without the bridge: identical left data admit different `r₀`, and
    identical right data admit different total strength;
  * `CombinedWitness` — a non-empty concrete witness in which both packages'
    canonical numerical witnesses are realised by one emitter
    (`trkSum = 1`, `f₁₀ = 1`, `r₀ = 2/5`, `r̄ = 8/25`).
-/
import Definitions

namespace ChemRelation

/-- (L) The Thomas–Reiche–Kuhn sum rule is exactly the canonical-commutator
    premise in the finite two-level model: for non-zero `mₑ` and `ℏ²`,
    `∑ₖ f k 0 = 1` holds iff `⟨0|[x,[H,x]]|0⟩ = ℏ²/mₑ`. -/
def CanonicalEquivalence : Prop :=
  ∀ M : TwoLevelEmitter, M.me ≠ 0 → M.hbarSq ≠ 0 →
    (totalStrength M = 1 ↔ TRK.CanonicalCommutator M.me M.hbarSq M.E M.x 0)

/-- (L) Saturation of the two-level model puts the whole oscillator strength on
    the single `0 → 1` line: `∑ₖ f k 0 = 1` and `f 1 0 = 1`. -/
def LineSaturates : Prop :=
  ∀ M : TwoLevelEmitter, Saturated M →
    totalStrength M = 1 ∧ lineStrength M = 1

/-- (L, R) **Conditional composition**: on one and the same emitter, the left
    saturation and the right Perrin law hold together once the dipoles are
    parallel (BP1) and the relaxation data are shared and physical (BP2).  The
    left supplies the unit total strength on the single line, the right supplies
    the orientation (`β = 0 ⇒ r₀ = 2/5`) and the depolarisation law. -/
def ComposedPrediction : Prop :=
  ∀ M : TwoLevelEmitter, Saturated M → ParallelDipoles M → SharedRelaxation M →
    totalStrength M = 1 ∧ lineStrength M = 1
      ∧ fundamentalAnisotropy M = 2 / 5
      ∧ steadyAnisotropy M = (2 / 5) / (1 + M.tau / M.theta)

/-- (L, R) The composed steady-state anisotropy is strictly positive and never
    exceeds the fundamental value `2/5`: rotational diffusion can only reduce
    the anisotropy, never enhance it. -/
def ComposedBound : Prop :=
  ∀ M : TwoLevelEmitter, Saturated M → ParallelDipoles M → SharedRelaxation M →
    0 < steadyAnisotropy M ∧ steadyAnisotropy M ≤ 2 / 5

/-- (L, R) Rigid-emitter limit (regime limit): letting the rotational
    correlation time grow without bound (`θ → ∞`, i.e. the emitter is
    immobilised) drives the composed steady-state anisotropy to the rigid value
    `r₀ = 2/5`. -/
def RigidLimit : Prop :=
  ∀ M : TwoLevelEmitter, Saturated M → ParallelDipoles M →
    M.I0 ≠ 0 → 0 < M.tau →
      Filter.Tendsto (fun theta : ℝ => steadyAnisotropyAt M theta)
        Filter.atTop (nhds (2 / 5))

/-- (Bridge necessity / non-implication) The left law does not determine the
    right one: two emitters with *identical* left data are both saturated, yet
    carry different fundamental anisotropies (`2/5` at `β = 0` versus `−1/5` at
    `β = π/2`).  Hence `Saturated M → r₀ = 2/5` is not derivable without BP1. -/
def BridgeNecessary : Prop :=
  SameLeftData wEmitter wEmitterPerp
    ∧ totalStrength wEmitter = 1
    ∧ totalStrength wEmitterPerp = 1
    ∧ fundamentalAnisotropy wEmitter ≠ fundamentalAnisotropy wEmitterPerp

/-- (Reverse independence / non-implication) The right law does not determine the
    left one: two emitters with *identical* right data (`β = 0`, same
    `τ, θ, I₀`) carry the same `r₀ = 2/5`, yet one saturates the sum rule
    (`∑ f = 1`) and the truncated one does not (`∑ f = 0`). -/
def AnisotropyBlindToSumRule : Prop :=
  SameRightData wEmitter wEmitterTruncated
    ∧ fundamentalAnisotropy wEmitter = fundamentalAnisotropy wEmitterTruncated
    ∧ totalStrength wEmitter = 1
    ∧ totalStrength wEmitterTruncated = 0
    ∧ (0 : ℝ) ≠ 1

/-- **Concrete non-empty witness**: the single emitter
    `mₑ = 1, ℏ² = 8, E = (0,1), x 0 1 = 2, β = 0, τ = 1, θ = 4, I₀ = 1`
    simultaneously satisfies every hypothesis of the composition (left
    saturation, left hermiticity, BP1, BP2) and realises both packages'
    canonical numerical witnesses:
    `∑ₖ f k 0 = 1`, `f 1 0 = 1`, `r₀ = 2/5`, `r̄ = 8/25 ≠ 0`. -/
def CombinedWitness : Prop :=
  Saturated wEmitter
    ∧ HermitianData wEmitter
    ∧ ParallelDipoles wEmitter
    ∧ SharedRelaxation wEmitter
    ∧ totalStrength wEmitter = 1
    ∧ lineStrength wEmitter = 1
    ∧ fundamentalAnisotropy wEmitter = 2 / 5
    ∧ steadyAnisotropy wEmitter = 8 / 25
    ∧ (8 / 25 : ℝ) ≠ 0

/-- **Main statement bundle** of the relation task. -/
def ResultStatement : Prop :=
  CanonicalEquivalence ∧ LineSaturates ∧ ComposedPrediction ∧ ComposedBound
    ∧ RigidLimit ∧ BridgeNecessary ∧ AnisotropyBlindToSumRule ∧ CombinedWitness

end ChemRelation
