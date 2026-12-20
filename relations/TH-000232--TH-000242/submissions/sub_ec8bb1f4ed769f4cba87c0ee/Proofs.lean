/-
  ChemRelation — Proofs.lean

  Relation TH-000232 (PHOTONQY) — TH-000242 (ESIPT), conditional composition.

  The proofs instantiate the accepted left theorems (`PHOTONQY.*`) on the two
  single-state decay stages induced by the right ESIPT network (`ESIPT.*`):

  * normal-state (transfer) stage: `kr := k_PT`, `knr := k_N`, so `kr + knr = Γ`;
  * tautomer (emission) stage:    `kr := k_{T,r}`, `knr := k_T - k_{T,r}`,
    so `kr + knr = k_T`.

  Composing the two left-form quantum yields gives the right emitted-photon
  count `N_{γ,T} = N0 * (k_{T,r}/k_T) * Y_T`; equivalently the whole cascade is
  a single effective emitting state with total rate `k_T Γ / k_PT`, nonradiative
  rate `k_T Γ / k_PT - k_{T,r}` and lifetime `τ_eff = Y_T / k_T`.
-/
import Definitions

namespace ChemRelation

open PHOTONQY ESIPT MeasureTheory

noncomputable section

/-! ## 0. Inhabitation of the joint candidate space -/

/-- The joint candidate space is inhabited by `witnessDatum`. -/
theorem bridgePremise_holds : bridgePremise :=
  ⟨witnessDatum⟩

/-! ## 1. Normal-state (transfer) stage -/

/-- The two left rate slots add up to the right total normal-state rate `Γ`. -/
theorem normal_rate_sum (D : JointDatum) :
    normalKrad D + normalKnr D = ESIPT.Γ D.p := by
  unfold normalKrad normalKnr ESIPT.Γ
  ring

/-- Left total rate at `(k_PT, k_N)` equals `Γ`. -/
theorem normal_totalRate (D : JointDatum) :
    PHOTONQY.totalRate (normalKrad D) (normalKnr D) = ESIPT.Γ D.p :=
  normal_rate_sum D

/-- Left single-state population at `(k_PT, k_N)` is exactly the ESIPT normal
population `N(t) = N0 exp(-Γ t)`. -/
theorem normal_population_eq (D : JointDatum) :
    PHOTONQY.population D.N0 (normalKrad D) (normalKnr D) = ESIPT.normalPop D.p D.N0 := by
  funext t
  unfold PHOTONQY.population ESIPT.normalPop
  rw [normal_totalRate D]
  have harg : -(ESIPT.Γ D.p) * t = -(ESIPT.Γ D.p * t) := neg_mul _ _
  rw [harg]

/-- The left decay-equation theorem transported to the ESIPT normal population. -/
theorem normal_hasDerivAt (D : JointDatum) (t : ℝ) :
    HasDerivAt (ESIPT.normalPop D.p D.N0)
      (-(ESIPT.Γ D.p) * ESIPT.normalPop D.p D.N0 t) t := by
  have h := PHOTONQY.population_hasDerivAt D.N0 (normalKrad D) (normalKnr D) t
  rw [normal_rate_sum D, normal_population_eq D] at h
  exact h

/-- The left lifetime at `(k_PT, k_N)` is `Γ⁻¹`. -/
theorem normal_lifetime (D : JointDatum) :
    PHOTONQY.lifetime (normalKrad D) (normalKnr D) = (ESIPT.Γ D.p)⁻¹ := by
  unfold PHOTONQY.lifetime
  rw [normal_totalRate D]

/-- The left photon-counting quantum yield at `(k_PT, k_N)` equals the ESIPT
integrated branch yield `Y_T = k_PT / Γ`. -/
theorem normal_quantumYield (D : JointDatum) :
    PHOTONQY.quantumYield D.N0 (normalKrad D) (normalKnr D) = ESIPT.branchYield D.p := by
  unfold normalKrad normalKnr
  rw [PHOTONQY.quantumYield_eq_rateRatio D.hN0 D.p.hPT (le_of_lt D.p.hN)]
  unfold ESIPT.branchYield ESIPT.Γ
  rw [add_comm D.p.k_PT D.p.k_N]

/-- The left photon count at `(k_PT, k_N)` equals `N0 * Y_T`. -/
theorem normal_photonCount (D : JointDatum) :
    PHOTONQY.photonCount D.N0 (normalKrad D) (normalKnr D)
      = D.N0 * ESIPT.branchYield D.p := by
  unfold normalKrad normalKnr
  rw [PHOTONQY.photonCount_eq D.p.hPT (le_of_lt D.p.hN)]
  unfold ESIPT.branchYield ESIPT.Γ
  rw [add_comm D.p.k_PT D.p.k_N, mul_div_assoc]

/-- The left photon-count integral at `(k_PT, k_N)` is the ESIPT integrated
transfer flux `∫ k_PT N(t) dt`. -/
theorem normal_photonCount_eq_integral (D : JointDatum) :
    PHOTONQY.photonCount D.N0 (normalKrad D) (normalKnr D)
      = ∫ t in Set.Ioi (0 : ℝ), D.p.k_PT * ESIPT.normalPop D.p D.N0 t := by
  rw [normal_photonCount D]
  exact (ESIPT.normalFlux_integral D.p D.N0).symm

/-- Uniqueness transport: any solution of `f' = -Γ f`, `f(0) = N0` on `t ≥ 0`
equals the ESIPT normal population, by the left uniqueness theorem. -/
theorem normal_unique (D : JointDatum) {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (-(ESIPT.Γ D.p) * f t) t)
    (h0 : f 0 = D.N0) :
    ∀ t : ℝ, 0 ≤ t → f t = ESIPT.normalPop D.p D.N0 t := by
  have hf' : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (-(normalKrad D + normalKnr D) * f t) t := by
    intro t ht
    have h := hf t ht
    rw [normal_rate_sum D]
    exact h
  have h := PHOTONQY.population_unique_nonneg (N0 := D.N0) (kr := normalKrad D)
    (knr := normalKnr D) (f := f) hf' h0
  intro t ht
  rw [h t ht, normal_population_eq D]

/-- Packaged normal-stage conclusions for every joint datum. -/
theorem normalStage_holds (D : JointDatum) : NormalStage D :=
  ⟨normal_totalRate D, normal_population_eq D, normal_lifetime D,
    fun t => normal_hasDerivAt D t, normal_quantumYield D,
    normal_photonCount_eq_integral D⟩

/-! ## 2. Tautomer (emission) stage -/

/-- The two left rate slots add up to the right tautomer loss rate `k_T`. -/
theorem tautomer_rate_sum (D : JointDatum) :
    tautomerKrad D + tautomerKnr D = D.p.k_T := by
  unfold tautomerKrad tautomerKnr
  ring

/-- Left total rate at `(k_{T,r}, k_T - k_{T,r})` equals `k_T`. -/
theorem tautomer_totalRate (D : JointDatum) :
    PHOTONQY.totalRate (tautomerKrad D) (tautomerKnr D) = D.p.k_T :=
  tautomer_rate_sum D

/-- Left lifetime at `(k_{T,r}, k_T - k_{T,r})` is `k_T⁻¹`. -/
theorem tautomer_lifetime (D : JointDatum) :
    PHOTONQY.lifetime (tautomerKrad D) (tautomerKnr D) = (D.p.k_T)⁻¹ := by
  unfold PHOTONQY.lifetime
  rw [tautomer_totalRate D]

/-- Left quantum yield at `(k_{T,r}, k_T - k_{T,r})` is the tautomer radiative
fraction `k_{T,r}/k_T`. -/
theorem tautomer_quantumYield (D : JointDatum) (hk : 0 < D.kTr) :
    PHOTONQY.quantumYield D.N0 (tautomerKrad D) (tautomerKnr D) = D.kTr / D.p.k_T := by
  have hknr : 0 ≤ D.p.k_T - D.kTr := sub_nonneg.mpr D.hkTr_le
  rw [show PHOTONQY.quantumYield D.N0 (tautomerKrad D) (tautomerKnr D)
        = PHOTONQY.quantumYield D.N0 D.kTr (D.p.k_T - D.kTr) from rfl]
  rw [PHOTONQY.quantumYield_eq_rateRatio D.hN0 hk hknr]
  rw [show D.kTr + (D.p.k_T - D.kTr) = D.p.k_T by ring]

/-- Left photon count at `(k_{T,r}, k_T - k_{T,r})` is `N0 * (k_{T,r}/k_T)`. -/
theorem tautomer_photonCount (D : JointDatum) (hk : 0 < D.kTr) :
    PHOTONQY.photonCount D.N0 (tautomerKrad D) (tautomerKnr D)
      = D.N0 * (D.kTr / D.p.k_T) := by
  have hknr : 0 ≤ D.p.k_T - D.kTr := sub_nonneg.mpr D.hkTr_le
  rw [show PHOTONQY.photonCount D.N0 (tautomerKrad D) (tautomerKnr D)
        = PHOTONQY.photonCount D.N0 D.kTr (D.p.k_T - D.kTr) from rfl]
  rw [PHOTONQY.photonCount_eq hk hknr]
  rw [show D.kTr + (D.p.k_T - D.kTr) = D.p.k_T by ring, mul_div_assoc]

/-- Packaged tautomer-stage conclusions for every joint datum. -/
theorem tautomerStage_holds (D : JointDatum) : TautomerStage D := by
  intro hk
  exact ⟨tautomer_totalRate D, tautomer_lifetime D, tautomer_quantumYield D hk,
    tautomer_photonCount D hk⟩

/-! ## 3. Conditional composition -/

/-- Degenerate zero-radiative case of the tautomer-stage quantum yield. -/
theorem tautomer_quantumYield_zero (D : JointDatum) (h0 : D.kTr = 0) :
    PHOTONQY.quantumYield D.N0 (tautomerKrad D) (tautomerKnr D) = 0 := by
  unfold tautomerKrad tautomerKnr
  rw [h0]
  simp [PHOTONQY.quantumYield, PHOTONQY.photonCount, PHOTONQY.population]

/-- Composition identity: the ESIPT emitted-photon count is
`N0 * Φ_tautomer * Φ_normal`, the product of two left-form single-state quantum
yields, and equals the integrated tautomer radiative flux. -/
theorem composition_holds (D : JointDatum) : Composition D := by
  constructor
  · rcases lt_or_eq_of_le D.hkTr_nonneg with hk | hk
    · rw [tautomer_quantumYield D hk, normal_quantumYield D]
      unfold ESIPT.photonCount
      ring
    · have h0 : D.kTr = 0 := hk.symm
      rw [tautomer_quantumYield_zero D h0]
      unfold ESIPT.photonCount
      rw [h0]
      simp
  · exact (ESIPT.photonCount_integral D.p D.N0 D.kTr D.hkTr_nonneg D.hkTr_le D.hGamma_ne).symm

/-! ## 4. Effective single-state representation -/

/-- Total rate of the effective single state: `k_{T,r} + (k_T Γ/k_PT - k_{T,r})
= k_T Γ / k_PT`. -/
theorem eff_totalRate (D : JointDatum) :
    PHOTONQY.totalRate D.kTr (effNonradiative D) = effTotalRate D := by
  unfold PHOTONQY.totalRate effNonradiative
  ring

/-- Effective lifetime equals `Y_T / k_T`. -/
theorem eff_lifetime (D : JointDatum) :
    PHOTONQY.lifetime D.kTr (effNonradiative D) = ESIPT.branchYield D.p / D.p.k_T := by
  unfold PHOTONQY.lifetime
  rw [eff_totalRate D]
  unfold effTotalRate ESIPT.branchYield ESIPT.Γ
  have hT : D.p.k_T ≠ 0 := ne_of_gt D.p.hT
  have hPT : D.p.k_PT ≠ 0 := ne_of_gt D.p.hPT
  have hΓ : D.p.k_N + D.p.k_PT ≠ 0 := ne_of_gt (ESIPT.Γ_pos D.p)
  field_simp

/-- The effective single-state quantum yield equals the ESIPT total emitted
photon count per initial excited state `N_{γ,T}/N0`. -/
theorem eff_quantumYield (D : JointDatum) (hk : 0 < D.kTr) :
    PHOTONQY.quantumYield D.N0 D.kTr (effNonradiative D)
      = ESIPT.photonCount D.p D.N0 D.kTr / D.N0 := by
  rw [PHOTONQY.quantumYield_eq_rateRatio D.hN0 hk (effNonradiative_nonneg D)]
  have htot : D.kTr + effNonradiative D = effTotalRate D := eff_totalRate D
  rw [htot]
  unfold effTotalRate ESIPT.photonCount ESIPT.branchYield ESIPT.Γ
  have hN0 : D.N0 ≠ 0 := ne_of_gt D.hN0
  have hPT : D.p.k_PT ≠ 0 := ne_of_gt D.p.hPT
  have hT : D.p.k_T ≠ 0 := ne_of_gt D.p.hT
  have hΓ : D.p.k_N + D.p.k_PT ≠ 0 := ne_of_gt (ESIPT.Γ_pos D.p)
  field_simp

/-- The effective single-state photon count equals the ESIPT emitted-photon
count `N_{γ,T}`. -/
theorem eff_photonCount (D : JointDatum) (hk : 0 < D.kTr) :
    PHOTONQY.photonCount D.N0 D.kTr (effNonradiative D) = ESIPT.photonCount D.p D.N0 D.kTr := by
  have h := eff_quantumYield D hk
  unfold PHOTONQY.quantumYield at h
  have hN0 : D.N0 ≠ 0 := ne_of_gt D.hN0
  have h2 := (div_eq_div_iff hN0 hN0).mp h
  exact mul_right_cancel₀ hN0 (by rw [h2, mul_comm])

/-- Left reconstruction `k_r = Φ/τ` applied to the effective single state gives
the tautomer radiative rate `k_{T,r}`. -/
theorem eff_radiativeRate (D : JointDatum) (hk : 0 < D.kTr) :
    D.kTr = PHOTONQY.radiativeRateFromYield
      (PHOTONQY.quantumYield D.N0 D.kTr (effNonradiative D))
      (PHOTONQY.lifetime D.kTr (effNonradiative D)) :=
  PHOTONQY.radiativeRate_from_yield D.hN0 hk (effNonradiative_nonneg D)

/-- Left reconstruction `k_nr = (1-Φ)/τ` applied to the effective single state
gives `k_T Γ / k_PT - k_{T,r}`. -/
theorem eff_nonradiativeRate (D : JointDatum) (hk : 0 < D.kTr) :
    effNonradiative D = PHOTONQY.nonradiativeRateFromYield
      (PHOTONQY.quantumYield D.N0 D.kTr (effNonradiative D))
      (PHOTONQY.lifetime D.kTr (effNonradiative D)) :=
  PHOTONQY.nonradiativeRate_from_yield D.hN0 hk (effNonradiative_nonneg D)

/-- Packaged effective single-state conclusions for every joint datum. -/
theorem effective_holds (D : JointDatum) : EffectiveSingleState D := by
  intro hk
  exact ⟨effNonradiative_nonneg D, eff_totalRate D, eff_quantumYield D hk,
    eff_photonCount D hk, eff_lifetime D, eff_radiativeRate D hk,
    eff_nonradiativeRate D hk⟩

/-! ## 5. Compatibility boundary / exclusion lemmas -/

/-- Boundary 1 (no trajectory identification): the tautomer population starts at
`0`, whereas every left single-state population with positive initial value
equals `N0 > 0` at `t = 0`; hence no choice of left single-state rates can make
`tautomerPop` a left population trajectory.  The composition is therefore a
statement about integrated yields, not a model equivalence of trajectories. -/
theorem boundary_tautomer_not_single_state (D : JointDatum) :
    ESIPT.tautomerPop D.p D.N0 0 = 0 ∧
    ¬ ∃ (kr knr : ℝ), 0 < kr ∧ 0 ≤ knr ∧
        ∀ t : ℝ, ESIPT.tautomerPop D.p D.N0 t = PHOTONQY.population D.N0 kr knr t := by
  refine ⟨ESIPT.tautomerPop_zero D.p D.N0, ?_⟩
  rintro ⟨kr, knr, -, -, h⟩
  have h0 := h 0
  rw [ESIPT.tautomerPop_zero D.p D.N0, PHOTONQY.population_zero] at h0
  linarith [D.hN0]

/-- Boundary 2 (radiative bound): when `k_{T,r} > k_T` the residual tautomer
nonradiative slot `k_T - k_{T,r}` is negative, so the left hypothesis
`0 ≤ knr` fails and the tautomer-stage mapping is outside its compatibility
domain. -/
theorem boundary_radiative_bound_exceeded (p : ESIPT.Params) {r : ℝ} (hr : p.k_T < r) :
    p.k_T - r < 0 :=
  sub_neg.mpr hr

/-- Boundary 3 (resonant degeneracy): for `k_N = k_PT = 1`, `k_T = 2` one has
`Γ = k_T`, the inherited condition `Γ ≠ k_T` fails, and the totalized closed
form `tautomerPop` at `t = 1` collapses to `0`.  This is why `JointDatum`
carries `hGamma_ne`; it is inherited from the right interface, not a new
physical premise. -/
theorem boundary_resonant_degenerate :
    ESIPT.Γ resonantParams = resonantParams.k_T ∧
    ESIPT.tautomerPop resonantParams 1 1 = 0 := by
  have hΓ : ESIPT.Γ resonantParams = resonantParams.k_T := by
    norm_num [ESIPT.Γ, resonantParams]
  refine ⟨hΓ, ?_⟩
  unfold ESIPT.tautomerPop
  rw [hΓ]
  simp

end

end ChemRelation