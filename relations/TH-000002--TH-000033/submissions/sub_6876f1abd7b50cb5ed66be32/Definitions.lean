/-
  ChemRelation — Definitions for the relation probe between

    Left  : TH-000002 v3 — Conical Intersection (锥形交叉, namespace `CI`)
            accepted artifact: submission `sub_c0fddfebb75a0cfd6ee10afa`,
            repo commit `24bdc23c5843e25471f55c22db382205fe2d9aa5`
    Right : TH-000033 v3 — Kasha-Vavilov Rule (Kasha–Vavilov 规则,
            namespace `KashaVavilov`)
            accepted artifact: submission `sub_898aeef261bd6266d3eab5ae`,
            repo commit `bf5b0d5ad0f8d6167e269ecb8e6f9faf7326f2c9`

  This module fixes the candidate symbol mappings and the candidate bridge
  premises that the relation analysis tests.  Nothing here is an axiom: every
  bridge is a structure or a predicate, and every comparison theorem in
  `Proofs.lean` carries the bridge premise as an explicit hypothesis.

  Candidate space / 候选空间:
  * C1 — interface comparison: both accepted interfaces are imported as
    source-annotated verbatim copies (`Proofs/LeftInterface`,
    `Proofs/RightInterface`) and compared declaration by declaration.  They
    share no declaration, no object and no unit system: the CI side is the
    algebra of a real symmetric 2×2 Hamiltonian (energies), the Kasha–Vavilov
    side is a finite level-kinetics card (rates in s⁻¹ and dimensionless
    yields).
  * C2 — formal mixing-factor bridge: the CI coupling and diagonal splitting
    are read as the *squared* matrix elements of a two-level rate table,
    $$(\mathrm{rad}_1,\mathrm{ic}_1)=(\kappa\,4b^2,\ \kappa\,(a-d)^2),$$
    with a common positive rate constant $\kappa$.  The resulting upper-level
    Kasha yield is the CI mixing factor $4b^2/\mathrm{gap}^2$.  `mixingRad`,
    `mixingIc`, `mixingUpper` encode this candidate; its status is
    *mathematical coincidence only* (see `report.json`).
  * C3 — scale-proportional yield bridge: arbitrary bridge functions from the
    CI parameters $(a,b,d)$ to a level `N` and rate tables $(\mathrm{rad},
    \mathrm{ic})$ satisfying `KashaVavilov.RateData` are allowed, and the CI
    gap is required to equal a nonzero scale times a Kasha yield at every CI
    parameter triple.  `KashaBridge`, `KashaUpperPremise`,
    `KashaFluoPremise` encode this candidate.

  Excluded from the candidate space / 候选空间排除项:
  * arbitrary-function zero-locus bridges that merely force
    `upperYield = 0` iff `CI.gap = 0` by choosing `rad 1` pointwise: such a
    bridge can be manufactured for any target and is unfalsifiable;
  * unit-ignoring direct identifications of a CI energy with a Kasha rate
    (s⁻¹) without a positive rate constant;
  * redefining or rewriting any declaration of either accepted interface.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

namespace ChemRelation

/-! ### C2 — the formal mixing-factor bridge -/

/-- Candidate rate table (radiative channel): level `1` carries
$\kappa\,4b^2$, every other level carries the neutral value `1`.  The value
`1` is a placeholder that keeps the table total; only level `1` is used by the
comparison theorems. -/
def mixingRad (κ _a b _d : ℝ) : ℕ → ℝ :=
  fun n => if n = 1 then κ * (4 * b ^ 2) else 1

/-- Candidate rate table (internal conversion): level `1` carries
$\kappa\,(a-d)^2$, every other level carries the neutral value `1`. -/
def mixingIc (κ a _b d : ℝ) : ℕ → ℝ :=
  fun n => if n = 1 then κ * ((a - d) ^ 2) else 1

/-- The Kasha upper-level yield at `N = 1` under the formal mixing-factor
bridge.  This is the quantity compared with the CI mixing factor in
`ChemRelation.mixingUpper_eq_mixingFactor`. -/
def mixingUpper (κ a b d : ℝ) : ℝ :=
  KashaVavilov.upperYield (mixingRad κ a b d) (mixingIc κ a b d) 1

/-- The CI mixing factor $4b^2/\mathrm{gap}^2$, written without division at the
degenerate point (where both numerator and denominator vanish). -/
def mixingFactor (a b d : ℝ) : ℝ :=
  4 * b ^ 2 / CI.gap a b d ^ 2

/-! ### C3 — the scale-proportional yield bridge -/

/-- A candidate cross-theory bridge from the CI parameter triple $(a,b,d)$ to
a Kasha–Vavilov level `N` and rate tables `rad`, `ic`.

The bridge functions are *arbitrary* (not restricted to polynomials): the
no-go theorem `ChemRelation.no_kasha_upper_bridge` must therefore use only the
universal range bound of the Kasha yields, not a functional-form restriction.
Neither Theory Card asserts the existence of such a bridge. -/
structure KashaBridge where
  /-- Candidate nonzero proportionality constant between an energy gap and a
  dimensionless Kasha yield. -/
  scale : ℝ
  /-- Candidate level index as a function of the CI parameters. -/
  level : ℝ → ℝ → ℝ → ℕ
  /-- Candidate radiative rate table as a function of the CI parameters. -/
  rad : ℝ → ℝ → ℝ → ℕ → ℝ
  /-- Candidate internal-conversion rate table as a function of the CI
  parameters. -/
  ic : ℝ → ℝ → ℝ → ℕ → ℝ

namespace KashaBridge

/-- The Kasha upper-level yield evaluated along the bridge. -/
def upperAt (B : KashaBridge) (a b d : ℝ) : ℝ :=
  KashaVavilov.upperYield (B.rad a b d) (B.ic a b d) (B.level a b d)

/-- The Kasha total fluorescence yield evaluated along the bridge. -/
def fluoAt (B : KashaBridge) (a b d : ℝ) : ℝ :=
  KashaVavilov.fluoYield (B.rad a b d) (B.ic a b d) (B.level a b d)

end KashaBridge

/-- **Upper-yield proportional bridge premise (C3).**  Along a candidate
bridge, the CI energy gap equals a nonzero scale times the Kasha upper-level
yield at every CI parameter triple, and the bridge supplies rate data
satisfying `KashaVavilov.RateData` at every triple.

This is the exact cross-theory identification that a `resultEquivalence`
verdict would have to certify.  It is not an assumption of the artifact: it is
the hypothesis refuted by `ChemRelation.no_kasha_upper_bridge`. -/
def KashaUpperPremise (B : KashaBridge) : Prop :=
  B.scale ≠ 0 ∧
    (∀ a b d : ℝ,
      KashaVavilov.RateData (B.rad a b d) (B.ic a b d) (B.level a b d)) ∧
    (∀ a b d : ℝ, CI.gap a b d = B.scale * B.upperAt a b d)

/-- **Fluorescence-yield proportional bridge premise (C3).**  Same as
`KashaUpperPremise`, with the total fluorescence yield in place of the
upper-level yield. -/
def KashaFluoPremise (B : KashaBridge) : Prop :=
  B.scale ≠ 0 ∧
    (∀ a b d : ℝ,
      KashaVavilov.RateData (B.rad a b d) (B.ic a b d) (B.level a b d)) ∧
    (∀ a b d : ℝ, CI.gap a b d = B.scale * B.fluoAt a b d)

/-- A bounded real-valued observable of the CI parameters.  The two fields
record exactly the range information used by the no-go theorem: nonnegativity
and the upper bound `1`. -/
structure BoundedBridge where
  /-- Candidate nonzero proportionality constant. -/
  scale : ℝ
  /-- The bounded observable. -/
  value : ℝ → ℝ → ℝ → ℝ
  /-- Nonnegativity of the observable. -/
  value_nonneg : ∀ a b d : ℝ, 0 ≤ value a b d
  /-- The observable is at most `1`. -/
  value_le_one : ∀ a b d : ℝ, value a b d ≤ 1

/-- **Abstract bounded-range premise.**  The CI gap equals a nonzero scale times
a bounded observable for every CI parameter triple. -/
def BoundedBridgePremise (B : BoundedBridge) : Prop :=
  B.scale ≠ 0 ∧ ∀ a b d : ℝ, CI.gap a b d = B.scale * B.value a b d

end ChemRelation
