/-
  Proof layer of the FCPOIS ↔ SB relation package (`ChemRelation`).

  `Statements.lean` already carries the proofs of the individual relation claims and assembles
  `ChemRelation.Result`; this module adds the non-vacuity corollaries and the audit trail that the
  submission is checked against.

  * `nonempty_bridge` — the bridge premise `FCBandBridge` is inhabited by the demo band.
  * `result_band_identity`, `result_centroid`, `result_variance`, `result_limit`,
    `result_exclusion` — the relation-critical fields of `ChemRelation.Result` restated for direct
    citation.
  * `#print axioms` lines record the logical dependencies of the main declarations; only the three
    standard principles are expected.

  本文件是关系的证明层：`Statements.lean` 已给出各条关系陈述的证明并组装 `ChemRelation.Result`，
  这里补上非平凡性推论与公理审计。
-/
import Statements

namespace ChemRelation

noncomputable section

/-- The bridge premise is inhabited: the demo band carries the normalised Poisson weights of the
left theory at `S = 2` on the levels `v = 0, 1`.

桥前提非空：示例带在 `S = 2` 时承载左理论在 `v = 0,1` 上的归一化 Poisson 权重。 -/
theorem nonempty_bridge : Nonempty (FCBandBridge 2 ![0, 1] SB.demoNu demoWeights 1) :=
  ⟨demoBridge⟩

/-- The main relation, as a projection of `ChemRelation.Result`.

主关系的投影。 -/
theorem result_band_identity {N : ℕ} (nu w : Fin N → ℝ) (hnu : ∀ i, 0 < nu i)
    (hT : fcCubeTotal nu w ≠ 0) (hW : (∑ i, w i) ≠ 0) (kappa n gl gu g : ℝ) :
    fcBandRate kappa n gl gu g nu w = ∑ i, SB.lineRate kappa n gl gu (g * w i) (nu i) :=
  Result.band_eq_line_sum nu w hnu hT hW kappa n gl gu g

/-- The band centroid in terms of the Huang–Rhys factor, as a projection of
`ChemRelation.Result`. -/
theorem result_centroid (S nu00 omega : ℝ) :
    ∑' v : ℕ, fcLineWavenumber nu00 omega v * FCPOIS.fcIntensity S v = nu00 - S * omega :=
  Result.band_centroid S nu00 omega

/-- The band variance in terms of the Huang–Rhys factor. -/
theorem result_variance (S nu00 omega : ℝ) :
    ∑' v : ℕ,
        (fcLineWavenumber nu00 omega v - (nu00 - S * omega)) ^ 2 * FCPOIS.fcIntensity S v =
      omega ^ 2 * S :=
  Result.band_variance S nu00 omega

/-- The zero-displacement regime limit. -/
theorem result_limit {nu0 nu1 kappa n gl gu g : ℝ} (h0 : 0 < nu0) (h1 : 0 < nu1) :
    fcBandRate kappa n gl gu g (![nu0, nu1] : Fin 2 → ℝ) (fcBandWeight 0 ![0, 1]) =
      SB.lineRate kappa n gl gu g nu0 :=
  Result.zero_displacement_limit h0 h1

/-- The exclusion point: the right theory's uniform shape combined with a Franck–Condon-weighted
band integral under-counts the summed line rates. -/
theorem result_exclusion :
    SB.bandRate 1 1 1 1 SB.demoNu (SB.constMomentShape SB.demoNu) (fcBandEps 1 demoWeights) <
      ∑ i, SB.lineRate 1 1 1 1 (demoWeights i) (SB.demoNu i) :=
  Result.uniform_shape_underestimates

/-- The concrete witness: the demo band's composed rate is the rational number
`(20000³ + 2·25000³)/3`. -/
theorem result_witness :
    fcBandRate 1 1 1 1 1 SB.demoNu demoWeights =
      ((20000 : ℝ) ^ 3 + 2 * (25000 : ℝ) ^ 3) / 3 :=
  Result.witness_rate

/-- The demo weights are `(1/3, 2/3)`. -/
theorem result_weights : demoWeights = ![1 / 3, 2 / 3] :=
  Result.witness_weights

end

end ChemRelation

/-! ### Audit trail: the logical dependencies of the main declarations -/

#print axioms ChemRelation.fcBandRate_eq_sum_lineRates
#print axioms ChemRelation.fcBand_centroid
#print axioms ChemRelation.fcBand_variance
#print axioms ChemRelation.demo_constMoment_lt
#print axioms ChemRelation.demo_fcBandRate
#print axioms ChemRelation.Result
