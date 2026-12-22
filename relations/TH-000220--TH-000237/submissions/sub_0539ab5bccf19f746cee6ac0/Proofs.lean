import Statements
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ChemRelation — proofs

Proofs of the primary distinguishability result `ChemRelation.Result`
(`relation_kind = distinguishability`), universal refutations of candidate
bridges BP1–BP4, the unit-convention statement BP5, scope boundaries for both
sides, and the non-vacuous concrete witness `ChemRelation.witness_instance`.

All cross-theory candidate bridges BP1–BP4 are *proved false* on explicit
witness models and are never assumed.  The main theorem `Result` assumes only
the intrinsic positivity inputs of TICT's rate/yield interface (`0 < A`,
`0 < T`, `0 < k_r`, `0 ≤ k_nr`) and, inside its joint-applicability conjunct,
the theories' own applicability gates (`VPT2.Regular M` and TICT's
`D_agg ∩ Θ = ∅`, `G(D_sol) < G(D_agg)`).
-/

open scoped BigOperators
open ChemLean.Kernel

namespace ChemRelation

noncomputable section

/-! ## TICT yield bounds and VPT2 concrete benchmark values -/

/-- For TICT's own Arrhenius CT rate `kCT` (`> 0` by `TICT.kCT_pos`), the LE
emission yield lies strictly in `(0, 1)` whenever `k_r > 0`, `k_nr ≥ 0`. -/
theorem tict_yield_pos_lt_one {Q : Type*} (C : PhysicalConstants) {A T k_r k_nr : ℝ}
    (hA : 0 < A) (hkr : 0 < k_r) (hnr : 0 ≤ k_nr)
    (G : Set Q → ℝ) (D : Set Q) :
    0 < TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G D) ∧
      TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G D) < 1 := by
  have hk : 0 < TICT.kCT C A hA T G D := TICT.kCT_pos C A hA T G D
  exact ⟨TICT.emissionYield_pos hkr hnr hk, TICT.emissionYield_lt_one hkr hnr hk⟩

theorem vpt2_bench_neg_zpe :
    VPT2.zeroPointEnergy (VPT2.oneModeModel (-64)) = -1 / 2 := by
  rw [VPT2.oneModeModel_zeroPointEnergy]
  norm_num

theorem vpt2_bench_pos_zpe :
    VPT2.zeroPointEnergy (VPT2.oneModeModel 64) = 3 / 2 := by
  rw [VPT2.oneModeModel_zeroPointEnergy]
  norm_num

/-! ## Pointwise refutations of candidate bridges BP1 and BP2 (at fixed VPT2 models) -/

theorem bridgePremise_neg_model_refuted {Q : Type*} (C : PhysicalConstants) {A T k_r k_nr : ℝ}
    (hA : 0 < A) (hkr : 0 < k_r) (hnr : 0 ≤ k_nr) (G : Set Q → ℝ) (D : Set Q) :
    ¬ bridgePremise (VPT2.oneModeModel (-64)) C A hA T G D k_r k_nr := by
  intro h
  unfold bridgePremise at h
  rw [VPT2.oneModeModel_anharmonic_negative] at h
  have hy := (tict_yield_pos_lt_one (T := T) C hA hkr hnr G D).1
  linarith

theorem bridgePremise_pos_model_refuted {Q : Type*} (C : PhysicalConstants) {A T k_r k_nr : ℝ}
    (hA : 0 < A) (hkr : 0 < k_r) (hnr : 0 ≤ k_nr) (G : Set Q → ℝ) (D : Set Q) :
    ¬ bridgePremise (VPT2.oneModeModel 64) C A hA T G D k_r k_nr := by
  intro h
  unfold bridgePremise at h
  rw [VPT2.oneModeModel_anharmonic_positive] at h
  have hy := (tict_yield_pos_lt_one (T := T) C hA hkr hnr G D).2
  linarith

theorem zpeYieldBridgePremise_neg_model_refuted {Q : Type*} (C : PhysicalConstants)
    {A T k_r k_nr : ℝ} (hA : 0 < A) (hkr : 0 < k_r) (hnr : 0 ≤ k_nr)
    (G : Set Q → ℝ) (D : Set Q) :
    ¬ zpeYieldBridgePremise (VPT2.oneModeModel (-64)) C A hA T G D k_r k_nr := by
  intro h
  unfold zpeYieldBridgePremise at h
  rw [vpt2_bench_neg_zpe] at h
  have hy := (tict_yield_pos_lt_one (T := T) C hA hkr hnr G D).1
  linarith

theorem zpeYieldBridgePremise_pos_model_refuted {Q : Type*} (C : PhysicalConstants)
    {A T k_r k_nr : ℝ} (hA : 0 < A) (hkr : 0 < k_r) (hnr : 0 ≤ k_nr)
    (G : Set Q → ℝ) (D : Set Q) :
    ¬ zpeYieldBridgePremise (VPT2.oneModeModel 64) C A hA T G D k_r k_nr := by
  intro h
  unfold zpeYieldBridgePremise at h
  rw [vpt2_bench_pos_zpe] at h
  have hy := (tict_yield_pos_lt_one (T := T) C hA hkr hnr G D).2
  linarith

/-! ## Refutations of candidate bridges BP3 and BP4 -/

/-- BP3 is refuted: `VPT2.resonantModel` satisfies the Fermi resonance
`ω_1 = 2 ω_0` (and is non-regular by `VPT2.not_regular_of_fermi_sign`), yet
TICT's Arrhenius CT rate is strictly positive (`TICT.kCT_pos`), so
`ω_s = 2 ω_r ↔ ¬ 0 < k_CT` fails. -/
theorem resonanceRateBridgePremise_refuted {Q : Type*} (C : PhysicalConstants)
    {A T : ℝ} (hA : 0 < A) (G : Set Q → ℝ) (D : Set Q) :
    ¬ resonanceRateBridgePremise VPT2.resonantModel 0 1 C A hA T G D := by
  intro h
  have hL : VPT2.resonantModel.omega 1 = 2 * VPT2.resonantModel.omega 0 := by
    norm_num [VPT2.resonantModel]
  have hnotreg : ¬ VPT2.Regular VPT2.resonantModel :=
    VPT2.not_regular_of_fermi_sign VPT2.resonantModel 0 1 (by
      norm_num [VPT2.resonantModel])
  have hR : ¬ (0 < TICT.kCT C A hA T G D) := (h.mp hL)
  exact hR (TICT.kCT_pos C A hA T G D)

/-- BP4 left-to-right failure: `Regular (oneModeModel 1)` holds, while the TICT
gate with flat barrier `G ≡ 0` fails (`0 < 0` is false). -/
theorem regimeBridgePremise_flat_refuted :
    ¬ regimeBridgePremise (VPT2.oneModeModel 1) TICT.witnessDomains
      TICT.witnessTheta (flatBarrier (Q := Fin 2) 0) := by
  intro h
  have hreg : VPT2.Regular (VPT2.oneModeModel 1) := VPT2.oneModeModel_regular 1
  have hrhs := h.mp hreg
  exact lt_irrefl (0 : ℝ) hrhs.2

/-- BP4 right-to-left failure: on TICT's witness network the TICT gate holds
(`D_agg ∩ Θ = ∅` and `G(D_sol) < G(D_agg)`), while `VPT2.resonantModel` is not
`Regular`. -/
theorem regimeBridgePremise_resonant_refuted :
    ¬ regimeBridgePremise VPT2.resonantModel TICT.witnessDomains
      TICT.witnessTheta TICT.witnessBarrier := by
  intro h
  have hL : VPT2.Regular VPT2.resonantModel :=
    h.mpr ⟨TICT.witness_disjoint, TICT.witness_barrier_gap_domains⟩
  exact VPT2.resonantModel_not_regular hL

/-! ## Main result -/

/-- **Primary result (`ChemRelation.Result`)**: quantitative and regime
distinguishability of TH-000220 (VPT2) and TH-000237 (TICT) on their accepted
interfaces.  Proved using `VPT2.zeroPointEnergy_eq_formula`,
`VPT2.zeroPointEnergy_eq_harmonic_add_anharmonic`, `VPT2.chi_symm`,
`VPT2.oneModeModel_zeroPointEnergy`, `VPT2.oneModeModel_anharmonic_negative`,
`VPT2.oneModeModel_anharmonic_positive`, `VPT2.oneModeModel_regular`,
`TICT.no_path_to_CT`, `TICT.kCT_lt_of_barrier_gt`, `TICT.emissionYield_agg_gt_sol`,
`TICT.reachesCT_mono_of_accessible`, `TICT.kCT_pos`, `TICT.emissionYield_pos`,
and `TICT.emissionYield_lt_one`. -/
theorem Result : ResultStatement := by
  unfold ResultStatement
  intro N M Q Dom step Θ C A k_r k_nr T hA hT hkr hnr G
  obtain ⟨hagg_pos, hagg_lt⟩ := tict_yield_pos_lt_one (T := T) C hA hkr hnr G Dom.D_agg
  obtain ⟨hsol_pos, hsol_lt⟩ := tict_yield_pos_lt_one (T := T) C hA hkr hnr G Dom.D_sol
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hagg_pos, hagg_lt, hsol_pos, hsol_lt⟩
  · exact ⟨VPT2.oneModeModel_regular (-64),
      VPT2.oneModeModel_anharmonic_negative, vpt2_bench_neg_zpe⟩
  · exact ⟨VPT2.oneModeModel_regular 64,
      VPT2.oneModeModel_anharmonic_positive, vpt2_bench_pos_zpe⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro heq
      rw [VPT2.oneModeModel_anharmonic_negative] at heq
      linarith
    · intro heq
      rw [vpt2_bench_pos_zpe] at heq
      linarith
    · intro heq
      rw [vpt2_bench_neg_zpe] at heq
      linarith
  · intro hreg hdisj hG
    refine ⟨VPT2.zeroPointEnergy_eq_formula M hreg,
      VPT2.zeroPointEnergy_eq_harmonic_add_anharmonic M hreg,
      fun r s => VPT2.chi_symm M r s, ?_, ?_⟩
    · exact ⟨TICT.no_path_to_CT hdisj,
        TICT.kCT_lt_of_barrier_gt C hA hT G hG,
        TICT.emissionYield_agg_gt_sol C hA hT hkr hnr G Dom.D_agg Dom.D_sol hG⟩
    · intro q hq
      exact TICT.reachesCT_mono_of_accessible Dom step Θ hq

/-! ## Proofs of companion statements -/

theorem bridge_refutations : BridgeRefutationStatement := by
  unfold BridgeRefutationStatement
  refine ⟨?_, ?_, ?_⟩
  · intro Q C A T k_r k_nr hA hkr hnr G D
    exact ⟨bridgePremise_neg_model_refuted C hA hkr hnr G D,
      bridgePremise_pos_model_refuted C hA hkr hnr G D⟩
  · intro Q C A T k_r k_nr hA hkr hnr G D
    exact ⟨zpeYieldBridgePremise_neg_model_refuted C hA hkr hnr G D,
      zpeYieldBridgePremise_pos_model_refuted C hA hkr hnr G D⟩
  · intro Q C A T hA G D
    exact resonanceRateBridgePremise_refuted C hA G D

theorem regime_independence : RegimeIndependenceStatement := by
  unfold RegimeIndependenceStatement
  have hreg1 : VPT2.Regular (VPT2.oneModeModel 1) := VPT2.oneModeModel_regular 1
  have hnreg : ¬ VPT2.Regular VPT2.resonantModel := VPT2.resonantModel_not_regular
  have htdisj : TICT.witnessDomains.D_agg ∩ TICT.witnessTheta = ∅ := TICT.witness_disjoint
  have htgap : TICT.witnessBarrier TICT.witnessDomains.D_sol <
      TICT.witnessBarrier TICT.witnessDomains.D_agg := TICT.witness_barrier_gap_domains
  have hflat_not : ¬ (TICT.witnessDomains.D_agg ∩ TICT.witnessTheta = ∅ ∧
      flatBarrier (Q := Fin 2) 0 TICT.witnessDomains.D_sol <
        flatBarrier (Q := Fin 2) 0 TICT.witnessDomains.D_agg) := by
    intro h
    exact lt_irrefl (0 : ℝ) h.2
  exact ⟨regimeBridgePremise_flat_refuted, regimeBridgePremise_resonant_refuted,
    ⟨hreg1, hflat_not⟩, ⟨hnreg, htdisj, htgap⟩,
    ⟨hreg1, htdisj, htgap⟩, ⟨hnreg, hflat_not⟩⟩

theorem left_boundary : LeftBoundaryStatement := by
  unfold LeftBoundaryStatement
  refine ⟨VPT2.resonantModel_not_regular, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact VPT2.not_regular_of_fermi VPT2.resonantModel 0 1 h
  · intro h
    exact VPT2.not_regular_of_fermi_sign VPT2.resonantModel 0 1 h
  · intro h
    exact VPT2.not_regular_of_combination VPT2.resonantModel 0 0 1 h
  · exact ⟨VPT2.oneModeModel_anharmonic_negative, VPT2.oneModeModel_anharmonic_positive⟩
  · intro r s
    exact VPT2.chi_symm VPT2.resonantModel r s

theorem right_boundary : RightBoundaryStatement := by
  unfold RightBoundaryStatement
  have hDagg : overlapDomains.D_agg = TICT.witnessDsol := rfl
  have hreach : TICT.ReachesCT TICT.witnessStep TICT.witnessTheta
      overlapDomains.D_agg 0 := by
    rw [hDagg]
    exact TICT.witness_path_sol
  refine ⟨?_, hreach, ?_, ?_, ?_, ?_⟩
  · intro he
    have hmem : (1 : Fin 2) ∈ overlapDomains.D_agg ∩ TICT.witnessTheta := by
      rw [hDagg]
      constructor <;> simp [TICT.witnessDsol, TICT.witnessTheta]
    rw [he] at hmem
    simp at hmem
  · intro hno
    exact hno 0 hreach
  · intro hq
    exact TICT.reachesCT_mono_of_accessible overlapDomains TICT.witnessStep
      TICT.witnessTheta hq
  · exact TICT.kFromBarrier_lt_of_barrier_gt TICT.witnessConstants
      TICT.witnessA_pos TICT.witnessT_pos (by norm_num : (0 : ℝ) < 1)
  · exact TICT.emissionYield_strictAnti (k_r := 1) (k_nr := 0) (k₁ := 1 / 2) (k₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- BP5 convention statement is proved directly (`rfl` on the two unit strings
and `decide` on their inequality). -/
theorem convention_holds : conventionBridgePremise := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- Non-vacuous non-implication between TICT's `NoCTPath` and VPT2's `Regular`
in both directions on explicit instances: resonance on the left coexists with
TICT's full `main_predictions` on `witnessDomains`, and regularity on the left
coexists with `ReachesCT` inside `D_agg` on `overlapDomains`. -/
theorem applicability_nonimplication_witnesses :
    ((¬ VPT2.Regular VPT2.resonantModel) ∧
      (TICT.NoCTPath TICT.witnessStep TICT.witnessTheta TICT.witnessDomains.D_agg ∧
        TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
            TICT.witnessBarrier TICT.witnessDomains.D_agg <
          TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
            TICT.witnessBarrier TICT.witnessDomains.D_sol ∧
        TICT.emissionYield 1 0
            (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
              TICT.witnessBarrier TICT.witnessDomains.D_sol) <
          TICT.emissionYield 1 0
            (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
              TICT.witnessBarrier TICT.witnessDomains.D_agg))) ∧
    (VPT2.Regular (VPT2.oneModeModel 64) ∧
      TICT.ReachesCT TICT.witnessStep TICT.witnessTheta overlapDomains.D_agg 0) := by
  have htmain := TICT.main_predictions TICT.witnessDomains TICT.witnessStep
    TICT.witnessTheta TICT.witness_disjoint TICT.witnessConstants
    TICT.witnessA_pos TICT.witnessT_pos (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) ≤ 0 by norm_num) TICT.witnessBarrier TICT.witness_barrier_gap_domains
  have hDagg : overlapDomains.D_agg = TICT.witnessDsol := rfl
  refine ⟨⟨VPT2.resonantModel_not_regular, htmain⟩, ?_, ?_⟩
  · exact VPT2.oneModeModel_regular 64
  · rw [hDagg]
    exact TICT.witness_path_sol

/-- Concrete non-empty witness with explicit numeric values, also applying
the primary theorem `ChemRelation.Result` at the witness models. -/
theorem witness_instance : WitnessStatement := by
  unfold WitnessStatement
  have hDsol : TICT.witnessBarrier TICT.witnessDomains.D_sol = 0 := by
    simp [TICT.witnessBarrier, TICT.witnessDomains, TICT.witnessDsol]
  have hDagg : TICT.witnessBarrier TICT.witnessDomains.D_agg = 1 := by
    simp [TICT.witnessBarrier, TICT.witnessDomains, TICT.witnessDagg]
  have hk_sol : TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos
      TICT.witnessT TICT.witnessBarrier TICT.witnessDomains.D_sol = 1 := by
    show TICT.kFromBarrier TICT.witnessConstants TICT.witnessA TICT.witnessA_pos
      TICT.witnessT (TICT.witnessBarrier TICT.witnessDomains.D_sol) = 1
    rw [hDsol]
    exact TICT.witness_k_sol
  have hk_agg : TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos
      TICT.witnessT TICT.witnessBarrier TICT.witnessDomains.D_agg = Real.exp (-1) := by
    show TICT.kFromBarrier TICT.witnessConstants TICT.witnessA TICT.witnessA_pos
      TICT.witnessT (TICT.witnessBarrier TICT.witnessDomains.D_agg) = Real.exp (-1)
    rw [hDagg]
    exact TICT.witness_k_agg
  have hy_sol : TICT.emissionYield 1 0
      (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
        TICT.witnessBarrier TICT.witnessDomains.D_sol) = 1 / 2 := by
    rw [hk_sol]
    norm_num [TICT.emissionYield]
  have hR := Result (VPT2.oneModeModel 64) TICT.witnessDomains TICT.witnessStep
    TICT.witnessTheta TICT.witnessConstants TICT.witnessA_pos TICT.witnessT_pos
    (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num) TICT.witnessBarrier
  have htdisj : TICT.witnessDomains.D_agg ∩ TICT.witnessTheta = ∅ := TICT.witness_disjoint
  have htgap : TICT.witnessBarrier TICT.witnessDomains.D_sol <
      TICT.witnessBarrier TICT.witnessDomains.D_agg := TICT.witness_barrier_gap_domains
  have hE := hR.2.2.2.2 (VPT2.oneModeModel_regular 64) htdisj htgap
  have htriple := hE.2.2.2.1
  have hy_bounds := hR.1
  have hy_lt : TICT.emissionYield 1 0
      (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
        TICT.witnessBarrier TICT.witnessDomains.D_sol) <
      TICT.emissionYield 1 0
        (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
          TICT.witnessBarrier TICT.witnessDomains.D_agg) := by
    rw [hy_sol]
    have hstep : TICT.emissionYield 1 0
        (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
          TICT.witnessBarrier TICT.witnessDomains.D_sol) <
        TICT.emissionYield 1 0
          (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
            TICT.witnessBarrier TICT.witnessDomains.D_agg) := htriple.2.2
    linarith
  exact ⟨vpt2_bench_pos_zpe, VPT2.oneModeModel_anharmonic_positive,
    VPT2.oneModeModel_anharmonic_negative, vpt2_bench_neg_zpe,
    hk_sol, hk_agg, hy_sol,
    ⟨hy_bounds.1, hy_bounds.2.1, hy_lt⟩,
    ⟨VPT2.oneModeModel_regular 64, VPT2.zeroPointEnergy_eq_formula _ (VPT2.oneModeModel_regular 64),
      htriple.1⟩,
    bridgePremise_neg_model_refuted TICT.witnessConstants TICT.witnessA_pos
      (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num)
      TICT.witnessBarrier TICT.witnessDomains.D_agg,
    zpeYieldBridgePremise_pos_model_refuted TICT.witnessConstants TICT.witnessA_pos
      (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 0 by norm_num)
      TICT.witnessBarrier TICT.witnessDomains.D_sol⟩

end

end ChemRelation
