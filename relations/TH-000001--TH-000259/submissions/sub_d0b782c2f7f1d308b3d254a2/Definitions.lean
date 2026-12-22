/-
  Bridge definitions and symbol mappings for the relation exploration between

    TH-000001 (v3)  Born–Oppenheimer Approximation (namespace `BO`,
                    submission `sub_1266695b8eaa37e931d89363`)
    TH-000259 (v1)  Electron Pair Density from the Second-Order Reduced Density
                    Matrix (namespace `PDEN2`, submission
                    `sub_1641329c50292aa964f2176c`)

  Candidate space: a clamped-nuclei model `M : BO.Model G (Fin N)` over a finite
  truncated electronic manifold of `N = n + 2` states, together with a family of
  clamped-nuclei `N`-electron wavefunctions `Ψ R` indexed by the same nuclear
  geometry `R : G`.  The bridge does not identify an energy with a pair density
  and performs no unit conversion between the SI quantities of `BO` and the
  atomic-unit convention of `PDEN2`.  It only asserts

    B1  every clamped-nuclei electronic wavefunction is measurable, normalized
        and antisymmetric (the hypotheses consumed by `PDEN2`), and
    B2  the `BO` relevance predicate selects exactly the ordered pairs of
        distinct states of the truncated manifold.

  Under B2 the ordered state pairs whose adiabatic gap and nonadiabaticity the
  single-surface hypothesis has to control are counted by the very counting
  functions `PDEN2.orderedPairCount` / `PDEN2.uniquePairCount` that normalize the
  electron pair density.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Data.Finset.Prod

namespace ChemRelation

noncomputable section

open MeasureTheory
open Classical

/-- Convention record for the shared nuclear-geometry index and for the strict
separation between the SI energy quantities of `BO` and the atomic-unit
convention of `PDEN2`.  The two sides are compared only through the geometry
index and through dimensionless pair counts. -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "R : G (BO geometry = PDEN2 wavefunction index); E_n(R), ΔE_ad, η, ε, tol (BO); Ψ_R, γ₂(r₁,r₂), N(N-1) (PDEN2)"
  unit := "BO energies and gaps stay in coherent SI joules and η stays dimensionless; PDEN2 keeps its atomic-unit convention with a dimensionless double integral; no energy/pair-density unit conversion is performed"
  reference := "Shared nuclear geometry R; truncated electronic manifold of N = n+2 states; PDEN2 spin-suppressed N-electron wavefunction family clamped at R"

/-- The double spatial integral of the electron pair density of one clamped-nuclei
wavefunction, i.e. the left-hand side of `PDEN2.pairDensity_integral_eq`. -/
def pairDensityIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) : ℝ :=
  ∫ r1, ∫ r2, PDEN2.pairDensity μ n Ψ r1 r2 ∂μ ∂μ

/-- **Bridge premise B1 (clamped-nuclei wavefunction bridge).**  At every nuclear
geometry the electronic state of the clamped-nuclei model is represented by a
measurable, normalized, antisymmetric `N`-electron wavefunction, i.e. it
satisfies exactly the three hypotheses consumed by the `PDEN2` interface. -/
def wavefunctionBridge {G X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : G → (Fin (n + 2) → X) → ℂ) : Prop :=
  ∀ R : G, PDEN2.IsAntisymmetric (Ψ R) ∧ Measurable (Ψ R) ∧ PDEN2.IsNormalized μ (Ψ R)

/-- **Bridge premise B2 (relevance bridge).**  At every nuclear geometry the
`BO` relevance predicate selects exactly the ordered pairs of distinct states of
the truncated manifold, so the pairs controlled by `BO.SingleSurface` are the
off-diagonal pairs of `Fin S`. -/
def relevanceBridge {G : Type*} {S : ℕ} (M : BO.Model G (Fin S)) : Prop :=
  ∀ (R : G) (n m : Fin S), M.relevant R n m ↔ m ≠ n

/-- The ordered state pairs `(n, m)` whose adiabatic gap and nonadiabaticity the
single-surface hypothesis has to control at geometry `R`. -/
def constrainedPairs {G : Type*} {S : ℕ} (M : BO.Model G (Fin S)) (R : G) :
    Finset (Fin S × Fin S) :=
  Finset.univ.filter (fun p => M.relevant R p.1 p.2 ∧ p.2 ≠ p.1)

/-- The states `m ≠ n` whose gap and coupling are constrained for the fixed
selected state `n` at geometry `R`. -/
def constrainedStates {G : Type*} {S : ℕ} (M : BO.Model G (Fin S)) (R : G)
    (n : Fin S) : Finset (Fin S) :=
  Finset.univ.filter (fun m => M.relevant R n m ∧ m ≠ n)

/-- Candidate bridge-free implication: the `BO` single-surface hypothesis alone
yields the `PDEN2` pair-density normalization at every geometry. -/
def BridgeFreeLeftToRight {G X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (M : BO.Model G (Fin (n + 2))) (n0 : Fin (n + 2)) (ε tol : ℝ)
    (Ψ : G → (Fin (n + 2) → X) → ℂ) : Prop :=
  BO.SingleSurface M n0 ε tol →
    ∀ R : G, pairDensityIntegral μ n (Ψ R) = (PDEN2.orderedPairCount (n + 2) : ℝ)

/-- Candidate bridge-free converse: the `PDEN2` pair-density normalization at
every geometry alone yields the `BO` single-surface hypothesis. -/
def BridgeFreeRightToLeft {G X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (M : BO.Model G (Fin (n + 2))) (n0 : Fin (n + 2)) (ε tol : ℝ)
    (Ψ : G → (Fin (n + 2) → X) → ℂ) : Prop :=
  (∀ R : G, pairDensityIntegral μ n (Ψ R) = (PDEN2.orderedPairCount (n + 2) : ℝ)) →
    BO.SingleSurface M n0 ε tol

/-- Proposition-level statement of the conditional composition.  Every conjunct
uses declarations of the two accepted interfaces: `BO.domain_mono` for the
transported single-surface domain, `PDEN2.pairDensity_integral_eq` for the
pair-density normalization, and `PDEN2.uniquePairCount_two_mul` for the shared
counting identity. -/
def ResultStatement {G X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (M : BO.Model G (Fin (n + 2))) (n0 : Fin (n + 2)) (ε' tol' : ℝ)
    (Ψ : G → (Fin (n + 2) → X) → ℂ) : Prop :=
  BO.SingleSurface M n0 ε' tol' ∧
  (∀ R : G, pairDensityIntegral μ n (Ψ R) = (PDEN2.orderedPairCount (n + 2) : ℝ)) ∧
  (∀ R : G, (constrainedPairs M R).card = PDEN2.orderedPairCount (n + 2)) ∧
  (∀ R : G, (constrainedStates M R n0).card = n + 1) ∧
  (∀ R : G, ((constrainedPairs M R).card : ℝ) = pairDensityIntegral μ n (Ψ R)) ∧
  PDEN2.orderedPairCount (n + 2) = 2 * PDEN2.uniquePairCount (n + 2)

end

end ChemRelation
