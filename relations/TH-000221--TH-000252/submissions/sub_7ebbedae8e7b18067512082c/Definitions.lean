/-
  Bridge definitions and symbol mappings for the relation exploration between

    TH-000221 (v1)  Exact Factorization of the Electron–Nuclear Wavefunction
                    (namespace `EXF`, submission `sub_ceb6791d793ca6372ce7c590`)
    TH-000252 (v1)  Aggregation Structure to Accessible-Configuration Confinement
                    (namespace `ChemLean.AIES`, submission `sub_f4c76169f414a86b87a249f0`)

  Candidate space: one nuclear-configuration type `Q` serves simultaneously as
  the nuclear-configuration space of AIES sublevel domains / barriers and as the
  nuclear-configuration index family of EXF at a fixed time slice.  Electronic
  slices `Ψ : Q → E` take values in a complex normed space `E`, and the EXF
  nuclear marginal density is `EXF.marginalDensity (Ψ q) = ‖Ψ q‖² = ‖χ q‖²`.

  The cross-theory bridge (`bridgePremise`, B1) says that the two environment
  potentials `U_sol`, `U_agg` of AIES are functions `f_sol`, `f_agg` of the
  gauge-invariant nuclear marginal density, not of the phase of `χ`.  Nothing in
  `Definitions.lean` asserts that real aggregation potentials obey this law;
  it is retained as an explicit hypothesis of `ChemRelation.Result`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ChemRelation

noncomputable section

/-- Unit and convention record for the cross-theory comparison, reusing the
    kernel `ChemLean.Kernel.QuantityConvention` used by both artifacts. -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "Ψ(q), χ(q), Φ(q), |χ(q)|² (EXF); F0, U_sol, U_agg, F_s, E, F_R, D_s(E), B_s(E) (AIES)"
  unit := "EXF marginal density is a real squared norm; AIES potentials use one common real energy unit; f_sol, f_agg map marginal density to that common energy unit; hb is a nonzero real parameter with physical instance EXF.hbar C"
  reference := "AIES common reactant reference F_R and funnel C; EXF phase gauge e^{iS/ħ} with partial normalization ‖Φ‖ = 1 on non-nodal slices"

/-! ## Symbol mappings between the two accepted interfaces -/

/-- Nuclear amplitude field of EXF at a fixed time slice, indexed by `q ∈ Q`. -/
def ampField {Q E : Type*} [NormedAddCommGroup E] (hb : ℝ) (S : Q → ℝ)
    (Ψ : Q → E) : Q → ℂ :=
  fun q => EXF.chi hb S Ψ q

/-- Conditional electronic amplitude field of EXF, indexed by `q ∈ Q`. -/
def condField {Q E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hb : ℝ) (S : Q → ℝ) (Ψ : Q → E) : Q → E :=
  fun q => EXF.phi hb S Ψ q

/-- EXF nuclear amplitude after the pointwise phase gauge with parameter `θ`:
    `χ_θ(q) = e^{-i θ(q)/ħ} χ(q)` (written exactly as in `EXF.gauge_invariance`). -/
def gaugedChi {Q E : Type*} [NormedAddCommGroup E] (hb : ℝ) (θ S : Q → ℝ)
    (Ψ : Q → E) : Q → ℂ :=
  fun q => EXF.phaseFactor hb (-(θ q)) * EXF.chi hb S Ψ q

/-- EXF conditional electronic amplitude after the pointwise phase gauge:
    `Φ_θ(q) = e^{i θ(q)/ħ} Φ(q)`. -/
def gaugedPhi {Q E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hb : ℝ) (θ S : Q → ℝ) (Ψ : Q → E) : Q → E :=
  fun q => EXF.phaseFactor hb (θ q) • EXF.phi hb S Ψ q

/-- Squared modulus `‖χ(q)‖²` of a complex nuclear amplitude field `χ : Q → ℂ`;
    by `EXF.nuclearAmplitude_marginal` this equals `EXF.marginalDensity (Ψ q)`. -/
def ampMarginalDensity {Q : Type*} (χ : Q → ℂ) (q : Q) : ℝ :=
  ‖χ q‖ ^ 2

/-- AIES environment potential `q ↦ f (‖χ(q)‖²)` built solely from the squared
    modulus (nuclear marginal density) of an amplitude field `χ`. -/
def marginalPotential {Q : Type*} (f : ℝ → ℝ) (χ : Q → ℂ) :
    ChemLean.AIES.Potential Q :=
  fun q => f (‖χ q‖ ^ 2)

/-- Phase-sensitive environment potential `q ↦ c · Re(χ(q))` built from the
    real part of the complex amplitude.  Used only to test and refute candidate
    bridge B3 (never assumed in `ChemRelation.Result`). -/
def ampRePotential {Q : Type*} (c : ℝ) (χ : Q → ℂ) :
    ChemLean.AIES.Potential Q :=
  fun q => c * (χ q).re

/-- **Bridge premise B1 (marginal-density potential bridge).**  Both AIES
    environment potentials are functions `f_sol`, `f_agg` of the EXF nuclear
    marginal density `EXF.marginalDensity (Ψ q)`.  Equivalently (by
    `EXF.nuclearAmplitude_marginal`) they are functions of `|χ(q)|²` in any
    gauge-equivalent exact factorization. -/
def bridgePremise {Q E : Type*} [NormedAddCommGroup E]
    (U_sol U_agg : ChemLean.AIES.Potential Q) (f_sol f_agg : ℝ → ℝ)
    (Ψ : Q → E) : Prop :=
  (∀ q, U_sol q = f_sol (EXF.marginalDensity (Ψ q))) ∧
  (∀ q, U_agg q = f_agg (EXF.marginalDensity (Ψ q)))

/-- Proposition-level statement of the conditional composition and cross-gauge
    observational equivalence.  Every component is a concrete statement about
    declarations from `EXF` and `ChemLean.AIES`. -/
def ResultStatement {Q E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hb : ℝ) (S θ : Q → ℝ) (Ψ : Q → E)
    (F0 U_sol U_agg : ChemLean.AIES.Potential Q) (C : Set Q)
    (F_R E_cut : ℝ) (f_sol f_agg : ℝ → ℝ) : Prop :=
  -- (1) reference exact factorization, partial normalization, marginal identity
  (∀ q, Ψ q = EXF.chi hb S Ψ q • EXF.phi hb S Ψ q) ∧
  (∀ q, ‖EXF.phi hb S Ψ q‖ = 1) ∧
  (∀ q, ‖EXF.chi hb S Ψ q‖ ^ 2 = EXF.marginalDensity (Ψ q)) ∧
  -- (2) gauged exact factorization, partial normalization, marginal identity
  (∀ q, Ψ q = gaugedChi hb θ S Ψ q • gaugedPhi hb θ S Ψ q) ∧
  (∀ q, ‖gaugedPhi hb θ S Ψ q‖ = 1) ∧
  (∀ q, ‖gaugedChi hb θ S Ψ q‖ ^ 2 = EXF.marginalDensity (Ψ q)) ∧
  -- (3) marginal potentials from reference and gauged amplitudes equal U_sol, U_agg
  (marginalPotential f_sol (ampField hb S Ψ) = U_sol) ∧
  (marginalPotential f_agg (ampField hb S Ψ) = U_agg) ∧
  (marginalPotential f_sol (gaugedChi hb θ S Ψ) = U_sol) ∧
  (marginalPotential f_agg (gaugedChi hb θ S Ψ) = U_agg) ∧
  -- (4) AIES effective potential order, sublevel inclusion, barrier monotonicity
  (∀ q, ChemLean.AIES.effectivePotential F0 U_sol q ≤
      ChemLean.AIES.effectivePotential F0 U_agg q) ∧
  (∀ E' : ℝ, ChemLean.AIES.accessibleDomain F0 U_agg E' ⊆
      ChemLean.AIES.accessibleDomain F0 U_sol E') ∧
  (ChemLean.AIES.barrier (ChemLean.AIES.effectivePotential F0 U_sol) F_R
      (ChemLean.AIES.accessibleDomain F0 U_sol E_cut) C ≤
    ChemLean.AIES.barrier (ChemLean.AIES.effectivePotential F0 U_agg) F_R
      (ChemLean.AIES.accessibleDomain F0 U_agg E_cut) C) ∧
  -- (5) cross-gauge invariance of marginal potentials built from gauged amplitudes
  (∀ (S' θ' : Q → ℝ),
      marginalPotential f_sol (gaugedChi hb θ' S' Ψ) = U_sol ∧
      marginalPotential f_agg (gaugedChi hb θ' S' Ψ) = U_agg) ∧
  -- (6) cross-gauge invariance of AIES accessible domains from those potentials
  (∀ (S' θ' : Q → ℝ) (E' : ℝ),
      ChemLean.AIES.accessibleDomain F0
          (marginalPotential f_sol (gaugedChi hb θ' S' Ψ)) E' =
        ChemLean.AIES.accessibleDomain F0 U_sol E' ∧
      ChemLean.AIES.accessibleDomain F0
          (marginalPotential f_agg (gaugedChi hb θ' S' Ψ)) E' =
        ChemLean.AIES.accessibleDomain F0 U_agg E') ∧
  -- (7) cross-gauge invariance of AIES barriers (even without finiteness)
  (∀ (S' θ' : Q → ℝ) (E' : ℝ),
      ChemLean.AIES.barrier
          (ChemLean.AIES.effectivePotential F0
            (marginalPotential f_sol (gaugedChi hb θ' S' Ψ))) F_R
          (ChemLean.AIES.accessibleDomain F0
            (marginalPotential f_sol (gaugedChi hb θ' S' Ψ)) E') C =
        ChemLean.AIES.barrier (ChemLean.AIES.effectivePotential F0 U_sol) F_R
          (ChemLean.AIES.accessibleDomain F0 U_sol E') C ∧
      ChemLean.AIES.barrier
          (ChemLean.AIES.effectivePotential F0
            (marginalPotential f_agg (gaugedChi hb θ' S' Ψ))) F_R
          (ChemLean.AIES.accessibleDomain F0
            (marginalPotential f_agg (gaugedChi hb θ' S' Ψ)) E') C =
        ChemLean.AIES.barrier (ChemLean.AIES.effectivePotential F0 U_agg) F_R
          (ChemLean.AIES.accessibleDomain F0 U_agg E') C)

end

end ChemRelation
