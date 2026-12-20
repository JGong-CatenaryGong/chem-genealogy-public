/-
  ChemRelation — Definitions.lean

  Relation TH-000232 (PHOTONQY, single prompt emitting state) — TH-000242 (ESIPT,
  irreversible two-state excited-state intramolecular proton transfer network).

  Configuration: conditional composition (条件组合).

  The joint candidate space `ChemRelation.JointDatum` pairs the right ESIPT
  two-state instance `p : ESIPT.Params` with an initial normal population
  `N0 > 0`, a tautomer radiative rate `kTr` satisfying `0 ≤ kTr ≤ p.k_T`, and the
  non-degeneracy condition `Γ p ≠ p.k_T` inherited from the right interface's
  explicit `tautomerPop` formula.  On this space two symbol mappings into the
  left single-state interface `PHOTONQY` are defined:

  * normal-state (transfer) stage: `kr := p.k_PT`, `knr := p.k_N`, so that
    `kr + knr = Γ p`;
  * tautomer (emission) stage: `kr := kTr`, `knr := p.k_T - kTr`, so that
    `kr + knr = p.k_T`.

  A third, derived mapping packages the whole two-step cascade as one effective
  single emitting state with total rate `k_T * Γ / k_PT` and nonradiative rate
  `k_T * Γ / k_PT - kTr`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open PHOTONQY ESIPT MeasureTheory

noncomputable section

/-- Joint candidate datum: an ESIPT two-state network instance together with the
initial normal population, the tautomer radiative rate and the inherited
non-degeneracy `Γ ≠ k_T`. -/
structure JointDatum where
  /-- ESIPT rate record `(k_N, k_PT, k_T)` with positive entries. -/
  p : ESIPT.Params
  /-- Initial normal-state population `N0 > 0`. -/
  N0 : ℝ
  hN0 : 0 < N0
  /-- Tautomer radiative rate `k_{T,r}` (written `kTr` in this file). -/
  kTr : ℝ
  hkTr_nonneg : 0 ≤ kTr
  hkTr_le : kTr ≤ p.k_T
  /-- Inherited non-degeneracy of the right interface's explicit `tautomerPop`. -/
  hGamma_ne : ESIPT.Γ p ≠ p.k_T

/-- Product-space bridge convention: the joint candidate space is inhabited.
This is a type convention, not a physical bridge premise. -/
def bridgePremise : Prop := Nonempty JointDatum

/-! ## Symbol mapping: left single-state parameters induced by the two stages -/

/-- Normal-state (transfer) stage: the left radiative slot receives the right
transfer rate `k_PT`. -/
def normalKrad (D : JointDatum) : ℝ := D.p.k_PT

/-- Normal-state (transfer) stage: the left nonradiative slot receives the right
normal-state loss rate `k_N`. -/
def normalKnr (D : JointDatum) : ℝ := D.p.k_N

/-- Tautomer (emission) stage: the left radiative slot receives the tautomer
radiative rate `k_{T,r}`. -/
def tautomerKrad (D : JointDatum) : ℝ := D.kTr

/-- Tautomer (emission) stage: the left nonradiative slot receives the residual
tautomer loss `k_T - k_{T,r}`. -/
def tautomerKnr (D : JointDatum) : ℝ := D.p.k_T - D.kTr

/-! ## Effective single emitting state for the whole two-step cascade -/

/-- Effective total decay rate of the single-state surrogate:
`k_eff = k_T * Γ / k_PT`. -/
def effTotalRate (D : JointDatum) : ℝ := D.p.k_T * ESIPT.Γ D.p / D.p.k_PT

/-- Effective nonradiative rate of the single-state surrogate:
`k_nr,eff = k_T * Γ / k_PT - k_{T,r}`. -/
def effNonradiative (D : JointDatum) : ℝ := effTotalRate D - D.kTr

/-- Effective single-state lifetime `τ_eff = (k_T * Γ / k_PT)⁻¹ = Y_T / k_T`. -/
def effLifetime (D : JointDatum) : ℝ := (effTotalRate D)⁻¹

/-! ## Hypothesis transfer -/

/-- The normal-stage left instance satisfies the left hypotheses `0 < kr`,
`0 ≤ knr`. -/
theorem normal_hyp (D : JointDatum) : 0 < normalKrad D ∧ 0 ≤ normalKnr D :=
  ⟨D.p.hPT, le_of_lt D.p.hN⟩

/-- For a strictly positive tautomer radiative rate the tautomer-stage left
instance satisfies the left hypotheses `0 < kr`, `0 ≤ knr`. -/
theorem tautomer_hyp (D : JointDatum) (hk : 0 < D.kTr) :
    0 < tautomerKrad D ∧ 0 ≤ tautomerKnr D :=
  ⟨hk, sub_nonneg.mpr D.hkTr_le⟩

/-- The effective total rate is positive. -/
theorem effTotalRate_pos (D : JointDatum) : 0 < effTotalRate D := by
  unfold effTotalRate
  exact div_pos (mul_pos D.p.hT (ESIPT.Γ_pos D.p)) D.p.hPT

/-- The effective nonradiative rate is nonnegative: `k_T Γ / k_PT ≥ k_T ≥ k_{T,r}`. -/
theorem effNonradiative_nonneg (D : JointDatum) : 0 ≤ effNonradiative D := by
  have hΓ_gt : D.p.k_PT < ESIPT.Γ D.p := by
    unfold ESIPT.Γ
    linarith [D.p.hN]
  have hratio : 1 < ESIPT.Γ D.p / D.p.k_PT := by
    rw [one_lt_div D.p.hPT]
    exact hΓ_gt
  have hmul : D.p.k_T < D.p.k_T * (ESIPT.Γ D.p / D.p.k_PT) := by
    have h := mul_lt_mul_of_pos_left hratio D.p.hT
    simpa using h
  have heq : D.p.k_T * ESIPT.Γ D.p / D.p.k_PT = D.p.k_T * (ESIPT.Γ D.p / D.p.k_PT) := by
    ring
  unfold effNonradiative effTotalRate
  rw [heq]
  linarith [D.hkTr_le]

/-! ## Packaged conclusions (used by `ChemRelation.Result`) -/

/-- Normal-state (transfer) stage: the left single-state law instantiated at
`(kr, knr) := (k_PT, k_N)` reproduces the ESIPT normal state, its lifetime, the
branch yield and the integrated transfer flux. -/
def NormalStage (D : JointDatum) : Prop :=
  PHOTONQY.totalRate (normalKrad D) (normalKnr D) = ESIPT.Γ D.p ∧
  PHOTONQY.population D.N0 (normalKrad D) (normalKnr D) = ESIPT.normalPop D.p D.N0 ∧
  PHOTONQY.lifetime (normalKrad D) (normalKnr D) = (ESIPT.Γ D.p)⁻¹ ∧
  (∀ t : ℝ, HasDerivAt (ESIPT.normalPop D.p D.N0)
      (-(ESIPT.Γ D.p) * ESIPT.normalPop D.p D.N0 t) t) ∧
  PHOTONQY.quantumYield D.N0 (normalKrad D) (normalKnr D) = ESIPT.branchYield D.p ∧
  PHOTONQY.photonCount D.N0 (normalKrad D) (normalKnr D)
    = ∫ t in Set.Ioi (0 : ℝ), D.p.k_PT * ESIPT.normalPop D.p D.N0 t

/-- Tautomer (emission) stage, stated for a strictly positive tautomer radiative
rate: the left single-state law instantiated at
`(kr, knr) := (k_{T,r}, k_T - k_{T,r})` gives the tautomer radiative fraction
`k_{T,r}/k_T`. -/
def TautomerStage (D : JointDatum) : Prop :=
  0 < D.kTr →
  PHOTONQY.totalRate (tautomerKrad D) (tautomerKnr D) = D.p.k_T ∧
  PHOTONQY.lifetime (tautomerKrad D) (tautomerKnr D) = (D.p.k_T)⁻¹ ∧
  PHOTONQY.quantumYield D.N0 (tautomerKrad D) (tautomerKnr D) = D.kTr / D.p.k_T ∧
  PHOTONQY.photonCount D.N0 (tautomerKrad D) (tautomerKnr D)
    = D.N0 * (D.kTr / D.p.k_T)

/-- Conditional composition: the ESIPT emitted-photon count is the product of
the two left-form single-state quantum yields (tautomer emission stage and
normal transfer stage), times `N0`; it equals the integrated tautomer radiative
flux of the right interface. -/
def Composition (D : JointDatum) : Prop :=
  ESIPT.photonCount D.p D.N0 D.kTr
    = D.N0 * PHOTONQY.quantumYield D.N0 (tautomerKrad D) (tautomerKnr D)
            * PHOTONQY.quantumYield D.N0 (normalKrad D) (normalKnr D) ∧
  ESIPT.photonCount D.p D.N0 D.kTr
    = ∫ t in Set.Ioi (0 : ℝ), D.kTr * ESIPT.tautomerPop D.p D.N0 t

/-- Effective single-state representation of the whole cascade: for
`k_{T,r} > 0` the left single-state identities hold with radiative rate
`k_{T,r}`, effective total rate `k_T Γ / k_PT`, effective nonradiative rate
`k_T Γ / k_PT - k_{T,r}` and effective lifetime `τ_eff = Y_T / k_T`. -/
def EffectiveSingleState (D : JointDatum) : Prop :=
  0 < D.kTr →
  0 ≤ effNonradiative D ∧
  PHOTONQY.totalRate D.kTr (effNonradiative D) = effTotalRate D ∧
  PHOTONQY.quantumYield D.N0 D.kTr (effNonradiative D)
    = ESIPT.photonCount D.p D.N0 D.kTr / D.N0 ∧
  PHOTONQY.photonCount D.N0 D.kTr (effNonradiative D)
    = ESIPT.photonCount D.p D.N0 D.kTr ∧
  PHOTONQY.lifetime D.kTr (effNonradiative D) = ESIPT.branchYield D.p / D.p.k_T ∧
  D.kTr = PHOTONQY.radiativeRateFromYield
      (PHOTONQY.quantumYield D.N0 D.kTr (effNonradiative D))
      (PHOTONQY.lifetime D.kTr (effNonradiative D)) ∧
  effNonradiative D = PHOTONQY.nonradiativeRateFromYield
      (PHOTONQY.quantumYield D.N0 D.kTr (effNonradiative D))
      (PHOTONQY.lifetime D.kTr (effNonradiative D))

/-! ## Concrete witnesses -/

/-- Concrete joint witness: the right principal witness `k_N = k_PT = k_T = 1`
with `N0 = 1` and `k_{T,r} = 1/2`.  Then `Γ = 2 ≠ 1 = k_T`, `Y_T = 1/2`,
`N_{γ,T} = 1/4`, and the effective single-state rate is `2`. -/
def witnessDatum : JointDatum where
  p := ESIPT.witnessParams
  N0 := 1
  hN0 := by norm_num
  kTr := 1 / 2
  hkTr_nonneg := by norm_num
  hkTr_le := by norm_num [ESIPT.witnessParams]
  hGamma_ne := by norm_num [ESIPT.Γ, ESIPT.witnessParams]

/-- Resonant (degenerate) parameter record `k_N = 1`, `k_PT = 1`, `k_T = 2`:
here `Γ = k_T`, so the right interface's explicit `tautomerPop` formula
(totalized division) degenerates and `hGamma_ne` fails.  Used only as a
compatibility-boundary witness; it is not a `JointDatum`. -/
def resonantParams : ESIPT.Params where
  k_N := 1
  k_PT := 1
  k_T := 2
  hN := by norm_num
  hPT := by norm_num
  hT := by norm_num

end

end ChemRelation