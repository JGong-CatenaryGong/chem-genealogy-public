/-
  ChemRelation — Statements.lean

  Relation TH-000232 (PHOTONQY, single prompt emitting state) — TH-000242 (ESIPT,
  irreversible two-state intramolecular proton-transfer network).

  Primary result: `ChemRelation.Result`, relation kind `conditionalComposition`.

  In the joint candidate space `ChemRelation.JointDatum` (an ESIPT rate record
  `p`, an initial normal population `N0 > 0`, a tautomer radiative rate
  `0 ≤ kTr ≤ p.k_T`, and the inherited non-degeneracy `Γ p ≠ p.k_T`):

  1. `NormalStage`: the left single-state law instantiated at
     `(kr, knr) := (k_PT, k_N)` reproduces the ESIPT normal state
     `N(t) = N0 exp(-Γ t)`, its decay equation and lifetime `Γ⁻¹`, and gives
     `Φ = Y_T = k_PT/Γ` and `N_γ = N0 Y_T = ∫ k_PT N(t) dt`.
  2. `TautomerStage`: for `kTr > 0`, the left law at
     `(kr, knr) := (kTr, k_T - kTr)` gives the tautomer radiative fraction
     `kTr/k_T` and photon count `N0 kTr/k_T`.
  3. `Composition`: the right emitted-photon count
     `N_{γ,T} = (kTr/k_T) N0 Y_T` equals `N0 · Φ_tautomer · Φ_normal`, the
     product of two left-form single-state quantum yields, and equals the
     integrated tautomer radiative flux `∫ kTr T(t) dt`.
  4. `EffectiveSingleState`: for `kTr > 0`, the whole cascade satisfies the left
     identities with radiative rate `kTr`, effective total rate `k_T Γ / k_PT`,
     effective nonradiative rate `k_T Γ / k_PT - kTr` and effective lifetime
     `τ_eff = Y_T / k_T` (`Φ_eff = N_{γ,T}/N0 = kTr τ_eff`, `kTr = Φ_eff/τ_eff`,
     `k_nr,eff = (1 - Φ_eff)/τ_eff`).

  No model equivalence of trajectories is claimed: `boundary_exclusion_point`
  records that the tautomer population starts at `0` and cannot be any left
  single-state population, and that the inherited condition `Γ ≠ k_T` is
  indispensable for the right interface's explicit `tautomerPop` closed form.
-/
import Proofs

namespace ChemRelation

open PHOTONQY ESIPT MeasureTheory

noncomputable section

/-- **Main relation result: conditional composition of two single-state
quantum-yield applications along the irreversible ESIPT chain.**

For every joint datum `D`:

* `NormalStage D`: the left model at `(k_PT, k_N)` is exactly the normal-state
  sector of the ESIPT network (`kr + knr = Γ`, `population = normalPop`,
  `Φ = Y_T`, `N_γ = ∫ k_PT N dt`);
* `TautomerStage D`: for `k_{T,r} > 0`, the left model at
  `(k_{T,r}, k_T - k_{T,r})` has `Φ = k_{T,r}/k_T`;
* `Composition D`: `N_{γ,T} = N0 · Φ_tautomer · Φ_normal`, which equals the
  integrated tautomer radiative flux and recovers the right main formula
  `N_{γ,T} = (k_{T,r}/k_T) N0 Y_T`;
* `EffectiveSingleState D`: the cascade obeys the left quantum-yield identities
  with effective lifetime `τ_eff = Y_T / k_T`. -/
theorem Result :
    bridgePremise ∧
    (∀ D : JointDatum, NormalStage D) ∧
    (∀ D : JointDatum, TautomerStage D) ∧
    (∀ D : JointDatum, Composition D) ∧
    (∀ D : JointDatum, EffectiveSingleState D) :=
  ⟨bridgePremise_holds, normalStage_holds, tautomerStage_holds,
    composition_holds, effective_holds⟩

/-- **Compatibility boundary / exclusion point.**

(1) The tautomer population starts at `0` while every left single-state
population with initial value `N0 > 0` equals `N0` at `t = 0`, so no left
single-state trajectory equals `tautomerPop`; the proved relation concerns
integrated yields and effective lifetimes, not trajectory identification.

(2) For the resonant record `k_N = k_PT = 1`, `k_T = 2` one has `Γ = k_T`; the
inherited condition `Γ ≠ k_T` fails and the totalized closed form `tautomerPop`
evaluates to `0` at `t = 1`, showing that `hGamma_ne` cannot be dropped from
the closed-form interface. -/
theorem boundary_exclusion_point (D : JointDatum) :
    (ESIPT.tautomerPop D.p D.N0 0 = 0 ∧
      ¬ ∃ (kr knr : ℝ), 0 < kr ∧ 0 ≤ knr ∧
          ∀ t : ℝ, ESIPT.tautomerPop D.p D.N0 t = PHOTONQY.population D.N0 kr knr t) ∧
    (ESIPT.Γ resonantParams = resonantParams.k_T ∧
      ESIPT.tautomerPop resonantParams 1 1 = 0) :=
  ⟨boundary_tautomer_not_single_state D, boundary_resonant_degenerate⟩

/-- **Non-empty concrete witness bundle.**

With `k_N = k_PT = k_T = 1`, `N0 = 1`, `k_{T,r} = 1/2`: `Γ = 2`, `Y_T = 1/2`,
the normal-stage left quantum yield is `1/2`, the tautomer-stage left quantum
yield is `1/2`, their product times `N0` is `1/4 = N_{γ,T}`, the effective
single-state rates are `k_eff = 2`, `k_nr,eff = 3/2` with `τ_eff = 1/2` and
effective photon count `1/4`. -/
theorem witness_concrete :
    bridgePremise ∧
    ESIPT.Γ witnessDatum.p = 2 ∧
    ESIPT.branchYield witnessDatum.p = 1 / 2 ∧
    PHOTONQY.quantumYield witnessDatum.N0 (normalKrad witnessDatum) (normalKnr witnessDatum) = 1 / 2 ∧
    PHOTONQY.quantumYield witnessDatum.N0 (tautomerKrad witnessDatum) (tautomerKnr witnessDatum) = 1 / 2 ∧
    ESIPT.photonCount witnessDatum.p witnessDatum.N0 witnessDatum.kTr = 1 / 4 ∧
    PHOTONQY.photonCount witnessDatum.N0 witnessDatum.kTr (effNonradiative witnessDatum) = 1 / 4 ∧
    PHOTONQY.lifetime witnessDatum.kTr (effNonradiative witnessDatum) = 1 / 2 ∧
    effTotalRate witnessDatum = 2 ∧
    effNonradiative witnessDatum = 3 / 2 ∧
    PHOTONQY.quantumYield witnessDatum.N0 (normalKrad witnessDatum) (normalKnr witnessDatum) *
      PHOTONQY.quantumYield witnessDatum.N0 (tautomerKrad witnessDatum) (tautomerKnr witnessDatum) *
      witnessDatum.N0 = 1 / 4 := by
  have hG : ESIPT.Γ witnessDatum.p = 2 := by
    norm_num [witnessDatum, ESIPT.witnessParams, ESIPT.Γ]
  have hY : ESIPT.branchYield witnessDatum.p = 1 / 2 := by
    simpa [witnessDatum] using ESIPT.witness_branchYield
  have hNQ :
      PHOTONQY.quantumYield witnessDatum.N0 (normalKrad witnessDatum) (normalKnr witnessDatum)
        = 1 / 2 := by
    rw [normal_quantumYield witnessDatum]
    exact hY
  have hTQ :
      PHOTONQY.quantumYield witnessDatum.N0 (tautomerKrad witnessDatum) (tautomerKnr witnessDatum)
        = 1 / 2 := by
    rw [tautomer_quantumYield witnessDatum (by norm_num [witnessDatum])]
    norm_num [witnessDatum, ESIPT.witnessParams]
  have hPC : ESIPT.photonCount witnessDatum.p witnessDatum.N0 witnessDatum.kTr = 1 / 4 := by
    simpa [witnessDatum] using ESIPT.witness_photonCount
  have hPCL :
      PHOTONQY.photonCount witnessDatum.N0 witnessDatum.kTr (effNonradiative witnessDatum)
        = 1 / 4 := by
    rw [eff_photonCount witnessDatum (by norm_num [witnessDatum])]
    exact hPC
  have hL :
      PHOTONQY.lifetime witnessDatum.kTr (effNonradiative witnessDatum) = 1 / 2 := by
    rw [eff_lifetime witnessDatum, hY]
    norm_num [witnessDatum, ESIPT.witnessParams]
  have hE : effTotalRate witnessDatum = 2 := by
    norm_num [effTotalRate, witnessDatum, ESIPT.witnessParams, ESIPT.Γ]
  have hEN : effNonradiative witnessDatum = 3 / 2 := by
    norm_num [effNonradiative, effTotalRate, witnessDatum, ESIPT.witnessParams, ESIPT.Γ]
  have hProd :
      PHOTONQY.quantumYield witnessDatum.N0 (normalKrad witnessDatum) (normalKnr witnessDatum) *
        PHOTONQY.quantumYield witnessDatum.N0 (tautomerKrad witnessDatum) (tautomerKnr witnessDatum) *
        witnessDatum.N0 = 1 / 4 := by
    rw [hNQ, hTQ]
    norm_num [witnessDatum]
  exact ⟨bridgePremise_holds, hG, hY, hNQ, hTQ, hPC, hPCL, hL, hE, hEN, hProd⟩

end

end ChemRelation