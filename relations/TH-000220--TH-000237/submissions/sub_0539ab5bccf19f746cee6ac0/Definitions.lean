import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation

/-!
# ChemRelation — symbol mappings and candidate bridge premises

Relation explored between:
* Left: **TH-000220** (VPT2 — vibrational second-order perturbation theory,
  wavenumber energies `cm^-1`, anharmonicity constants `χ_rs`, resonance
  denominators and the nonresonance predicate `VPT2.Regular`);
* Right: **TH-000237** (TICT — twisted intramolecular charge transfer in a
  constrained two-state LE*–CT* torsional network, molar barriers `J/mol`,
  Arrhenius CT rates `s⁻¹`, dimensionless LE emission yields `Y_LE`).

The two interfaces share `ℝ` as the scalar type and
`ChemLean.Kernel.QuantityConvention` as a convention record, but they share
no state space, no physical unit, and no cross-theory map between vibrational
wavenumbers/force constants and torsional free-energy barriers/rates.  Rather
than inventing an unsourced physical bridge, we define explicit symbol-map
wrappers and explicit *candidate* bridge premises (`Prop`-valued definitions).
Candidate bridges `bridgePremise` (BP1), `zpeYieldBridgePremise` (BP2),
`resonanceRateBridgePremise` (BP3), and `regimeBridgePremise` (BP4) are tested
and **refuted** by concrete witnesses in `Proofs.lean` (hence `excluded`);
`conventionBridgePremise` (BP5) records the unit convention separation and is
proved (`convention`).  None of these excluded candidates is assumed by the
main result `ChemRelation.Result`.
-/

open scoped BigOperators
open ChemLean.Kernel

namespace ChemRelation

noncomputable section

/-! ## Symbol-map definitions (interface-level, non-identifying) -/

/-- Left symbol map: VPT2 vibrational term value `G(v)` in numerical `cm^-1`. -/
def vpt2TermValue {N : ℕ} (M : VPT2.VPT2Model N) (v : Fin N → ℕ) : ℝ :=
  VPT2.vpt2Energy M v

/-- Left symbol map: VPT2 zero-point energy `G(0)` in numerical `cm^-1`. -/
def vpt2ZPE {N : ℕ} (M : VPT2.VPT2Model N) : ℝ :=
  VPT2.zeroPointEnergy M

/-- Left symbol map: VPT2 anharmonic zero-point correction `∑_{s≥r} χ_rs/4`. -/
def vpt2AnharmonicShift {N : ℕ} (M : VPT2.VPT2Model N) : ℝ :=
  VPT2.anharmonicZeroPoint M

/-- Right symbol map: TICT finite-barrier Arrhenius rate `k(G) = A e^{-G/(RT)}`. -/
def tictBarrierRate (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T G : ℝ) : ℝ :=
  TICT.kFromBarrier C A hA T G

/-- Right symbol map: TICT domain-dependent CT rate `k_CT(D)`. -/
def tictDomainRate {Q : Type*} (C : PhysicalConstants) (A : ℝ) (hA : 0 < A)
    (T : ℝ) (G : Set Q → ℝ) (D : Set Q) : ℝ :=
  TICT.kCT C A hA T G D

/-- Right symbol map: TICT LE emission yield `Y_LE = k_r/(k_r + k_nr + k_CT)`. -/
def tictYield (k_r k_nr k_CT : ℝ) : ℝ :=
  TICT.emissionYield k_r k_nr k_CT

/-! ## Candidate bridge premises (tested in `Statements.lean` / `Proofs.lean`) -/

/-- BP1 candidate bridge (`excluded`): direct numerical identification of
VPT2's anharmonic zero-point correction (in `cm^-1`) with TICT's dimensionless
LE emission yield evaluated at the actual Arrhenius CT rate. -/
def bridgePremise {N : ℕ} {Q : Type*} (M : VPT2.VPT2Model N)
    (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T : ℝ)
    (G : Set Q → ℝ) (D : Set Q) (k_r k_nr : ℝ) : Prop :=
  VPT2.anharmonicZeroPoint M = TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G D)

/-- BP2 candidate bridge (`excluded`): direct numerical identification of
VPT2's total zero-point energy `G(0)` (in `cm^-1`) with TICT's dimensionless
LE emission yield at the actual CT rate. -/
def zpeYieldBridgePremise {N : ℕ} {Q : Type*} (M : VPT2.VPT2Model N)
    (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T : ℝ)
    (G : Set Q → ℝ) (D : Set Q) (k_r k_nr : ℝ) : Prop :=
  VPT2.zeroPointEnergy M = TICT.emissionYield k_r k_nr (TICT.kCT C A hA T G D)

/-- BP3 candidate bridge (`excluded`): candidate correspondence between a
VPT2 Fermi resonance condition `ω_s = 2 ω_r` and TICT kinetic breakdown
(non-positive CT rate `¬ 0 < k_CT`).  Because `k_CT > 0` for every real barrier
and `A > 0`, the right-hand side is false while the left-hand side is true on
`VPT2.resonantModel`. -/
def resonanceRateBridgePremise {N : ℕ} {Q : Type*} (M : VPT2.VPT2Model N)
    (r s : Fin N) (C : PhysicalConstants) (A : ℝ) (hA : 0 < A) (T : ℝ)
    (G : Set Q → ℝ) (D : Set Q) : Prop :=
  M.omega s = 2 * M.omega r ↔ ¬ (0 < TICT.kCT C A hA T G D)

/-- BP4 candidate bridge (`excluded`): candidate equivalence of applicability
gates, identifying VPT2 uniform nonresonance `VPT2.Regular M` with the TICT
aggregation applicability gate `D_agg ∩ Θ = ∅ ∧ G(D_sol) < G(D_agg)`. -/
def regimeBridgePremise {N : ℕ} {Q : Type*} (M : VPT2.VPT2Model N)
    (Dom : TICT.AccessibleDomains Q) (Θ : Set Q) (G : Set Q → ℝ) : Prop :=
  VPT2.Regular M ↔ (Dom.D_agg ∩ Θ = ∅ ∧ G Dom.D_sol < G Dom.D_agg)

/-- BP5 convention statement (`convention`): the recorded quantity conventions
on the two interfaces are explicitly distinct (`cm^-1` wavenumber convention on
the left benchmark vs rates `s⁻¹`, barriers `J/mol`, temperature `K`, unitless
torsional configuration on the right).  Proved directly by `rfl`/`decide`. -/
def conventionBridgePremise : Prop :=
  (VPT2.oneModeModel (1 : ℝ)).convention.unit = "cm^-1" ∧
    TICT.networkConvention.unit =
      "rates s⁻¹; barriers J/mol; temperature K; torsional configuration unitless" ∧
    TICT.networkConvention.unit ≠ (VPT2.oneModeModel (1 : ℝ)).convention.unit

/-! ## Auxiliary concrete torsional domain for boundary witnesses -/

/-- A torsional domain pair without topological exclusion: `D_agg = {0,1}`
contains the CT-forming configuration `1 ∈ Θ`, while `D_sol = Set.univ`
contains `D_agg`.  Used to show that `TICT.no_path_to_CT`'s disjointness
premise is genuinely necessary (`NoCTPath` fails here) and to instantiate
`TICT.reachesCT_mono_of_accessible` non-vacuously. -/
def overlapDomains : TICT.AccessibleDomains (Fin 2) where
  D_agg := {0, 1}
  D_sol := Set.univ
  subset := Set.subset_univ _

/-- Flat barrier function `G ≡ c` on a domain set type: used to make
`G D_sol < G D_agg` fail (`c < c` is false) independently of topology. -/
def flatBarrier {Q : Type*} (c : ℝ) : Set Q → ℝ := fun _ => c

end

end ChemRelation
