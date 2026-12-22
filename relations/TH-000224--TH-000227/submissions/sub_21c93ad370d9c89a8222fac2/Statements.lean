import Definitions

/-!
# ChemRelation — statements

Primary declaration `ChemRelation.Result` (conditional composition of
TH-000224 SGM and TH-000227 ACHYB under the explicit bridge premise
`ChemRelation.bridgePremise`), compatibility boundary lemmas, and the
nonemptiness witness statement.
-/

namespace ChemRelation

open MeasureTheory Set
open scoped Interval BigOperators

/-- **Primary statement — conditional composition.**
For every orbital-rotation model `M : SGM.RotationModel K` and every
density-fixed adiabatic-connection path `P` satisfying the explicit bridge
premise `bridgePremise M P`, the fully interacting (`λ = 1`) ground state of
the path pulls back along the bridging bijection to a point `κ₁` of the
orbital-rotation space which

1. is a global minimum of the SGM energy `M.E` (by transfer of the path's
   `groundState_minimizes` at `λ = 1`);
2. is an SCF stationary point (`SGM.IsSCF`, i.e. `M.G κ₁ = 0`) — by SGM's
   `SGM.globalMin_isSCF`;
3. has vanishing squared gradient (`SGM.gradSq M κ₁ = 0`) — by SGM's
   `SGM.globalMin_gradSq_zero`;
4. coexists with the exact adiabatic-connection correlation-energy integral
   for the path — ACHYB's
   `ChemLean.ACHYB.correlationEnergy_eq_integral_ee_sub_zeroCoupling`.

Under the bridge, SCF stationarity at the interacting ground state and the
exact correlation integral therefore hold simultaneously; neither side's
conclusion is weakened. -/
def ResultStatement : Prop :=
  ∀ {K : ℕ} (M : SGM.RotationModel K) (P : ChemLean.ACHYB.AdiabaticConnectionPath),
    bridgePremise M P →
    ∃ κ₁ : SGM.Rot K, SGM.IsGlobalMin M κ₁ ∧ SGM.IsSCF M κ₁ ∧
      SGM.gradSq M κ₁ = 0 ∧
      ChemLean.ACHYB.correlationEnergy P =
        ∫ lam in (0 : ℝ)..1,
          (ChemLean.ACHYB.couplingEE P lam - ChemLean.ACHYB.couplingEE P 0)

/-- Left scope boundary recorded by TH-000224: a zero of the squared-gradient
objective need not be an energy minimum — the indefinite quadratic model
`saddleModel` has an SCF stationary point at the origin with `J = 0` which is
not a local minimum of the energy.  This bounds the composed result: bridge
transfer goes through *global* minimality, not through zeros of `J`. -/
def LeftBoundaryStatement : Prop :=
  SGM.IsSCF SGM.saddleModel 0 ∧ SGM.gradSq SGM.saddleModel 0 = 0 ∧
    ¬ IsLocalMin SGM.saddleModel.E 0

/-- Right scope boundary recorded by TH-000227: the exact exchange endpoint
separates the full exchange–correlation integral from the correlation
integral — `linearWitness` has `E_x = 2 ≠ 0`, hence `E_xc ≠ E_c`.  This
bounds the composed result: the bridge concerns the fully interacting
(`λ = 1`) endpoint, not the exchange endpoint `λ = 0`. -/
def RightBoundaryStatement : Prop :=
  ChemLean.ACHYB.xcEnergy ChemLean.ACHYB.linearWitness ≠
    ChemLean.ACHYB.correlationEnergy ChemLean.ACHYB.linearWitness

/-- Nonemptiness witness: the bridge class is inhabited by the concrete pair
(`ChemRelation.shiftModel`, `ChemRelation.shiftPath`), and the composed
conclusions instantiate on it — the pulled-back interacting ground state is
the global minimum `κ₀ = 1` of the shifted quadratic, an SCF stationary
point with `J = 0`, with nonzero correlation energy `E_c = 1/6` in exact
integral form. -/
def WitnessStatement : Prop :=
  bridgePremise shiftModel shiftPath ∧
    (∃ κ₁ : SGM.Rot 1, SGM.IsGlobalMin shiftModel κ₁ ∧ SGM.IsSCF shiftModel κ₁ ∧
      SGM.gradSq shiftModel κ₁ = 0 ∧
      ChemLean.ACHYB.correlationEnergy shiftPath = 1 / 6) ∧
    ChemLean.ACHYB.correlationEnergy shiftPath =
      ∫ lam in (0 : ℝ)..1,
        (ChemLean.ACHYB.couplingEE shiftPath lam - ChemLean.ACHYB.couplingEE shiftPath 0)

end ChemRelation
