import Definitions

/-!
# ChemRelation — statements

Relation kind: `distinguishability` (status `proved`).

Primary statement `ChemRelation.ResultStatement` (proved as
`ChemRelation.Result` in `Proofs.lean`) establishes on the accepted
interfaces:

1. TICT emission yields evaluated at TICT's own Arrhenius CT rates are always
   strictly inside `(0, 1)` (for `k_r > 0`, `k_nr ≥ 0`, `A > 0`), on both
   accessible domains `D_agg` and `D_sol`.
2. VPT2 zero-point energies and anharmonic zero-point corrections on concrete
   `Regular` models realize values strictly below `0` (`-1/2`, `-1`) and
   strictly above `1` (`3/2`, `1`), so neither observable is identified with
   TICT's yield by range.
3. Even when VPT2's `Regular` gate and TICT's aggregation hypotheses hold
   simultaneously, both sides' exact theorems hold side by side (`G(0)`
   formula, harmonic/anharmonic split, `χ` symmetry on the left; path
   exclusion, CT rate ordering, yield enhancement, and reachability
   monotonicity on the right) while their outputs remain range-separated and
   their applicability gates remain logically independent.

Companion statements record the universal refutation of the tested candidate
bridges BP1–BP4 (`BridgeRefutationStatement`, `RegimeIndependenceStatement`),
each side's own scope boundaries (`LeftBoundaryStatement`,
`RightBoundaryStatement`), the unit-convention proposition
(`conventionBridgePremise`, BP5), and a non-vacuous concrete witness
(`WitnessStatement`) with explicit numerical values.
-/

open scoped BigOperators
open ChemLean.Kernel

namespace ChemRelation

noncomputable section

/-- Primary statement: joint quantitative and regime distinguishability on
the accepted interfaces.  It assumes only the intrinsic positivity inputs of
the TICT yield/rate interface (`hA`, `hT`, `hkr`, `hnr`); no cross-theory
physical bridge premise is assumed. -/
def ResultStatement : Prop :=
  ∀ {N : ℕ} (M : VPT2.VPT2Model N)
    {Q : Type*} (Dom : TICT.AccessibleDomains Q) (step : Q → Q → Prop) (Θ : Set Q)
    (C : PhysicalConstants) {A k_r k_nr T : ℝ}
    (hA : 0 < A) (_hT : 0 < T) (_hkr : 0 < k_r) (_hnr : 0 ≤ k_nr)
    (G : Set Q → ℝ),
    -- (a) TICT yields at TICT's own `kCT` rates are strictly in `(0, 1)`:
    (0 < TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G Dom.D_agg) ∧
      TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G Dom.D_agg) < 1 ∧
      0 < TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G Dom.D_sol) ∧
      TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G Dom.D_sol) < 1) ∧
    -- (b) Concrete `Regular` VPT2 benchmarks realize values outside `(0, 1)`:
    (VPT2.Regular (VPT2.oneModeModel (-64)) ∧
      VPT2.anharmonicZeroPoint (VPT2.oneModeModel (-64)) = (-1 : ℝ) ∧
      VPT2.zeroPointEnergy (VPT2.oneModeModel (-64)) = (-1 / 2 : ℝ)) ∧
    (VPT2.Regular (VPT2.oneModeModel 64) ∧
      VPT2.anharmonicZeroPoint (VPT2.oneModeModel 64) = (1 : ℝ) ∧
      VPT2.zeroPointEnergy (VPT2.oneModeModel 64) = (3 / 2 : ℝ)) ∧
    -- (c) Direct observable identities fail pointwise on this TICT instance:
    (TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G Dom.D_agg) ≠
        VPT2.anharmonicZeroPoint (VPT2.oneModeModel (-64)) ∧
      TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G Dom.D_agg) ≠
        VPT2.zeroPointEnergy (VPT2.oneModeModel 64) ∧
      TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G Dom.D_sol) ≠
        VPT2.zeroPointEnergy (VPT2.oneModeModel (-64))) ∧
    -- (d) When both applicability gates hold simultaneously, both sides'
    -- exact interface theorems hold side by side (joint validity), without
    -- collapsing either side's observables or applicability regime:
    (VPT2.Regular M → Dom.D_agg ∩ Θ = ∅ → G Dom.D_sol < G Dom.D_agg →
      (VPT2.zeroPointEnergy M =
          M.G0 + (∑ r : Fin N, M.omega r / 2) +
            ∑ p ∈ VPT2.orderedPairs N, VPT2.chi M p.1 p.2 / 4) ∧
       (VPT2.zeroPointEnergy M =
          M.G0 + VPT2.harmonicZeroPoint M + VPT2.anharmonicZeroPoint M) ∧
       (∀ r s : Fin N, VPT2.chi M r s = VPT2.chi M s r) ∧
       (TICT.NoCTPath step Θ Dom.D_agg ∧
         TICT.kCT C A hA T G Dom.D_agg < TICT.kCT C A hA T G Dom.D_sol ∧
         TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G Dom.D_sol) <
           TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G Dom.D_agg)) ∧
       (∀ q : Q, TICT.ReachesCT step Θ Dom.D_agg q →
         TICT.ReachesCT step Θ Dom.D_sol q))

/-- Universal refutation of candidate observable-identity bridges BP1 and BP2
and candidate resonance-rate bridge BP3, for **every** TICT parameter choice
with positive `A`, positive `k_r`, nonnegative `k_nr` (and any real `T`). -/
def BridgeRefutationStatement : Prop :=
  (∀ {Q : Type*} (C : PhysicalConstants) {A T k_r k_nr : ℝ}
      (hA : 0 < A) (_hkr : 0 < k_r) (_hnr : 0 ≤ k_nr) (G : Set Q → ℝ) (D : Set Q),
    ¬ bridgePremise (VPT2.oneModeModel (-64)) C A hA T G D k_r k_nr ∧
    ¬ bridgePremise (VPT2.oneModeModel 64) C A hA T G D k_r k_nr) ∧
  (∀ {Q : Type*} (C : PhysicalConstants) {A T k_r k_nr : ℝ}
      (hA : 0 < A) (_hkr : 0 < k_r) (_hnr : 0 ≤ k_nr) (G : Set Q → ℝ) (D : Set Q),
    ¬ zpeYieldBridgePremise (VPT2.oneModeModel (-64)) C A hA T G D k_r k_nr ∧
    ¬ zpeYieldBridgePremise (VPT2.oneModeModel 64) C A hA T G D k_r k_nr) ∧
  (∀ {Q : Type*} (C : PhysicalConstants) {A T : ℝ}
      (hA : 0 < A) (G : Set Q → ℝ) (D : Set Q),
    ¬ resonanceRateBridgePremise VPT2.resonantModel 0 1 C A hA T G D)

/-- Logical independence of the two applicability gates (`Regular M` vs
`D_agg ∩ Θ = ∅ ∧ G(D_sol) < G(D_agg)`): candidate equivalence BP4 fails in
both directions, and all four truth-table combinations `(Regular, TICT gate)`
are realized by explicit models.  The `(T, T)` row simultaneously witnesses
that the two gates are compatible (non-contradictory). -/
def RegimeIndependenceStatement : Prop :=
  (¬ regimeBridgePremise (VPT2.oneModeModel 1) TICT.witnessDomains
      TICT.witnessTheta (flatBarrier (Q := Fin 2) 0)) ∧
  (¬ regimeBridgePremise VPT2.resonantModel TICT.witnessDomains
      TICT.witnessTheta TICT.witnessBarrier) ∧
  (VPT2.Regular (VPT2.oneModeModel 1) ∧
    ¬ (TICT.witnessDomains.D_agg ∩ TICT.witnessTheta = ∅ ∧
       flatBarrier (Q := Fin 2) 0 TICT.witnessDomains.D_sol <
         flatBarrier (Q := Fin 2) 0 TICT.witnessDomains.D_agg)) ∧
  (¬ VPT2.Regular VPT2.resonantModel ∧
    (TICT.witnessDomains.D_agg ∩ TICT.witnessTheta = ∅ ∧
      TICT.witnessBarrier TICT.witnessDomains.D_sol <
        TICT.witnessBarrier TICT.witnessDomains.D_agg)) ∧
  (VPT2.Regular (VPT2.oneModeModel 1) ∧
    (TICT.witnessDomains.D_agg ∩ TICT.witnessTheta = ∅ ∧
      TICT.witnessBarrier TICT.witnessDomains.D_sol <
        TICT.witnessBarrier TICT.witnessDomains.D_agg)) ∧
  (¬ VPT2.Regular VPT2.resonantModel ∧
    ¬ (TICT.witnessDomains.D_agg ∩ TICT.witnessTheta = ∅ ∧
       flatBarrier (Q := Fin 2) 0 TICT.witnessDomains.D_sol <
         flatBarrier (Q := Fin 2) 0 TICT.witnessDomains.D_agg))

/-- Left (VPT2) scope boundary: ordinary VPT2 non-regularity is triggered by
Fermi denominators (`ω_s - 2ω_r = 0` and `2ω_r - ω_s = 0`) and combination
denominators (`ω_r + ω_s - ω_t = 0`); anharmonic zero-point corrections are
not sign-fixed; and `χ` symmetry (`VPT2.chi_symm`) is algebraic and holds even
on the non-regular resonant model (it does not repair singular formulas). -/
def LeftBoundaryStatement : Prop :=
  (¬ VPT2.Regular VPT2.resonantModel) ∧
  (2 * VPT2.resonantModel.omega 0 - VPT2.resonantModel.omega 1 = 0 →
    ¬ VPT2.Regular VPT2.resonantModel) ∧
  (VPT2.resonantModel.omega 1 - 2 * VPT2.resonantModel.omega 0 = 0 →
    ¬ VPT2.Regular VPT2.resonantModel) ∧
  (VPT2.resonantModel.omega 0 + VPT2.resonantModel.omega 0 -
      VPT2.resonantModel.omega 1 = 0 →
    ¬ VPT2.Regular VPT2.resonantModel) ∧
  (VPT2.anharmonicZeroPoint (VPT2.oneModeModel (-64)) = (-1 : ℝ) ∧
    VPT2.anharmonicZeroPoint (VPT2.oneModeModel 64) = (1 : ℝ)) ∧
  (∀ r s : Fin 2, VPT2.chi VPT2.resonantModel r s = VPT2.chi VPT2.resonantModel s r)

/-- Right (TICT) scope boundary: `TICT.no_path_to_CT` genuinely requires the
disjointness premise `D_agg ∩ Θ = ∅` — on `overlapDomains` where
`D_agg = {0,1}` meets `Θ = {1}`, a CT-reaching path exists inside `D_agg` and
`NoCTPath` fails; reachability monotonicity (`TICT.reachesCT_mono_of_accessible`)
nonetheless transports this path to `D_sol`; and TICT's rate/yield ordering
results (`TICT.kFromBarrier_lt_of_barrier_gt`, `TICT.emissionYield_strictAnti`)
hold strictly on positive Arrhenius parameters. -/
def RightBoundaryStatement : Prop :=
  (¬ (overlapDomains.D_agg ∩ TICT.witnessTheta = ∅)) ∧
  TICT.ReachesCT TICT.witnessStep TICT.witnessTheta overlapDomains.D_agg 0 ∧
  (¬ TICT.NoCTPath TICT.witnessStep TICT.witnessTheta overlapDomains.D_agg) ∧
  (TICT.ReachesCT TICT.witnessStep TICT.witnessTheta overlapDomains.D_agg 0 →
    TICT.ReachesCT TICT.witnessStep TICT.witnessTheta overlapDomains.D_sol 0) ∧
  (TICT.kFromBarrier TICT.witnessConstants TICT.witnessA TICT.witnessA_pos
      TICT.witnessT 1 <
    TICT.kFromBarrier TICT.witnessConstants TICT.witnessA TICT.witnessA_pos
      TICT.witnessT 0) ∧
  (TICT.emissionYield 1 0 (1 / 2) > TICT.emissionYield 1 0 1)

/-- Non-empty concrete witness: instantiates both interfaces on the explicit
one-mode VPT2 models (`oneModeModel 64`, `oneModeModel (-64)`) and TICT's
two-point torsional network (`witnessDomains`, `witnessStep`, `witnessTheta`,
`witnessConstants`, `witnessA`, `witnessT`, `witnessBarrier`), exhibiting
exact numeric values of rates, yields, and zero-point energies, the strict
yield enhancement `1/2 < Y_agg`, and pointwise failures of candidate bridges
BP1 and BP2 on these concrete parameters. -/
def WitnessStatement : Prop :=
  (VPT2.zeroPointEnergy (VPT2.oneModeModel 64) = (3 / 2 : ℝ)) ∧
  (VPT2.anharmonicZeroPoint (VPT2.oneModeModel 64) = (1 : ℝ)) ∧
  (VPT2.anharmonicZeroPoint (VPT2.oneModeModel (-64)) = (-1 : ℝ)) ∧
  (VPT2.zeroPointEnergy (VPT2.oneModeModel (-64)) = (-1 / 2 : ℝ)) ∧
  (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
      TICT.witnessBarrier TICT.witnessDomains.D_sol = 1) ∧
  (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
      TICT.witnessBarrier TICT.witnessDomains.D_agg = Real.exp (-1)) ∧
  (TICT.emissionYield 1 0
      (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
        TICT.witnessBarrier TICT.witnessDomains.D_sol) = (1 / 2 : ℝ)) ∧
  (0 < TICT.emissionYield 1 0
      (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
        TICT.witnessBarrier TICT.witnessDomains.D_agg) ∧
    TICT.emissionYield 1 0
      (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
        TICT.witnessBarrier TICT.witnessDomains.D_agg) < 1 ∧
    TICT.emissionYield 1 0
      (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
        TICT.witnessBarrier TICT.witnessDomains.D_sol) <
      TICT.emissionYield 1 0
        (TICT.kCT TICT.witnessConstants TICT.witnessA TICT.witnessA_pos TICT.witnessT
          TICT.witnessBarrier TICT.witnessDomains.D_agg)) ∧
  (VPT2.Regular (VPT2.oneModeModel 64) ∧
    VPT2.zeroPointEnergy (VPT2.oneModeModel 64) =
      (VPT2.oneModeModel 64).G0 +
        (∑ r : Fin 1, (VPT2.oneModeModel 64).omega r / 2) +
        ∑ p ∈ VPT2.orderedPairs 1, VPT2.chi (VPT2.oneModeModel 64) p.1 p.2 / 4 ∧
    TICT.NoCTPath TICT.witnessStep TICT.witnessTheta TICT.witnessDomains.D_agg) ∧
  (¬ bridgePremise (VPT2.oneModeModel (-64)) TICT.witnessConstants TICT.witnessA
      TICT.witnessA_pos TICT.witnessT TICT.witnessBarrier TICT.witnessDomains.D_agg 1 0) ∧
  (¬ zpeYieldBridgePremise (VPT2.oneModeModel 64) TICT.witnessConstants TICT.witnessA
      TICT.witnessA_pos TICT.witnessT TICT.witnessBarrier TICT.witnessDomains.D_sol 1 0)

end

end ChemRelation
