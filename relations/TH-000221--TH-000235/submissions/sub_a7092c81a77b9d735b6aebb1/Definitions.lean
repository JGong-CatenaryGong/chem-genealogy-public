/-
  Bridge definitions and symbol mappings for the relation exploration between

    TH-000221 (v1)  Exact Factorization of the Electron–Nuclear Wavefunction
                    (namespace `EXF`, submission `sub_ceb6791d793ca6372ce7c590`)
    TH-000235 (v1)  Conical-Intersection Seam Accessibility in a Compact
                    Confined Domain (namespace `CISEAM`, submission
                    `sub_2f3728b295605a08e7cd4979`)

  Candidate space: at a fixed time slice, one topological nuclear-configuration
  type `Q` is simultaneously the EXF family index and the CISEAM coordinate
  space.  The bridge does not equate a marginal density with an energy gap.
  It only requires every positive-gap point in the confined domain to be a
  non-nodal electronic slice, so CISEAM can supply EXF's applicability premise.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

/-- Convention record for the fixed-time coordinate mapping and the strict
separation between probability-density and energy units. -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "Q, Ψ(q), χ(q), Φ(q), ρ(q) (EXF); a(q), b(q), d(q), ΔE(q), C, D (CISEAM)"
  unit := "EXF norms and marginal density retain their electronic L² convention; CISEAM coefficients and gap retain their common energy unit; the bridge compares only zero/nonzero applicability predicates and performs no numerical unit conversion"
  reference := "Fixed time slice with shared nuclear coordinate Q; EXF phase gauge e^{iS/ħ}; CISEAM static two-level seam and compact confined domain D"

/-- The non-nodal applicability predicate of EXF restricted to `D`. -/
def nonNodalOn {Q E : Type*} [Zero E] (D : Set Q) (Ψ : Q → E) : Prop :=
  ∀ q ∈ D, Ψ q ≠ 0

/-- Strict positivity of the CISEAM adiabatic gap restricted to `D`. -/
def positiveGapOn {Q : Type*} [TopologicalSpace Q]
    (D : Set Q) (a b d : Q → ℝ) : Prop :=
  ∀ q ∈ D, 0 < CISEAM.gap a b d q

/-- **Bridge premise B1 (positive-gap-to-non-nodal applicability bridge).**
Every point of `D` with a strictly positive adiabatic gap is a non-nodal
 electronic slice.  This is a logical inclusion of applicability regions, not a
physical or numerical identification of the wavefunction norm with the gap. -/
def bridgePremise {Q E : Type*} [TopologicalSpace Q] [Zero E]
    (D : Set Q) (Ψ : Q → E) (a b d : Q → ℝ) : Prop :=
  ∀ q ∈ D, 0 < CISEAM.gap a b d q → Ψ q ≠ 0

/-- Proposition-level statement of the conditional composition.  All conjuncts
use declarations from the two accepted interfaces: non-nodality, a uniform
positive gap, confined-path exclusion, and the three EXF factorization results. -/
def ResultStatement {Q E : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hbar : ℝ) (S : Q → ℝ) (Ψ : Q → E) (a b d : Q → ℝ) (D : Set Q) : Prop :=
  nonNodalOn D Ψ ∧
  (∃ ε > 0, ∀ q ∈ D, ε ≤ CISEAM.gap a b d q) ∧
  (∀ γ : CISEAM.ConfinedPath D,
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ.toFun t ∉ CISEAM.seam a b d) ∧
  (∀ q ∈ D,
    Ψ q = EXF.chi hbar S Ψ q • EXF.phi hbar S Ψ q ∧
      ‖EXF.phi hbar S Ψ q‖ = 1 ∧
      ‖EXF.chi hbar S Ψ q‖ ^ 2 = EXF.marginalDensity (Ψ q))

/-- Constant unit complex wavefunction family used in the positive witness and
in the converse-direction exclusion example. -/
def oneFamily {Q : Type*} : Q → ℂ := fun _ => 1

/-- Constant zero complex wavefunction family used only to refute the
unbridged implication from positive gap to non-nodality. -/
def zeroFamily {Q : Type*} : Q → ℂ := fun _ => 0

end

end ChemRelation
