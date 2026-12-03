/-
  ChemRelation — Definitions for the relation probe between
  TH-000002 Conical Intersection (锥形交叉, namespace `CI`) and
  TH-000103 Phase-Matched Second-Harmonic Generation
  (二次谐波产生的相位匹配, namespace `SHG`).

  This module fixes the *candidate symbol mapping* and the *candidate bridge
  premises* that the relation analysis tests.  Nothing here is an axiom: every
  bridge is a structure or a predicate, and every comparison theorem in
  `Proofs.lean` carries the bridge as an explicit hypothesis.

  Candidate space / 候选空间:
  * C1 — interface comparison: the two accepted interfaces are imported as
    source-annotated copies (`Proofs.LeftInterface`, `Proofs.RightInterface`)
    and compared declaration by declaration.  They share no declaration, no
    object and no unit system.
  * C2 — algebraic proportional bridge: the CI detuning `x = (a-d)/2` and
    coupling `y = b` are read as polynomial functions of the SHG propagation
    length `L`, and the CI gap squared is compared with a nonzero multiple of
    the SHG intensity.  `CandidateBridge` / `BridgePremise` encode this.
  * C3 — zero-locus alignment bridge: the same polynomial map is required to
    make the CI degeneracy locus coincide with the SHG zero-conversion locus.
    `ZeroLocusIdentification` encodes this.

  Excluded from the candidate space / 候选空间排除项:
  * arbitrary (non-algebraic) functions `L ↦ (x,y)`: such a bridge can always
    be manufactured (for any nonnegative target `T(L)` take `x(L) = T(L)/2`,
    `y(L) = 0`), so it cannot support a falsifiable relation;
  * variable identifications that ignore the declared units: CI entries and
    `CI.gap` are energies, `SHG.shgIntensity` is an intensity, `L` is a
    length and `Δk` is a wavenumber;
  * redefining or rewriting any declaration of either accepted interface.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section

namespace ChemRelation

/-! ### Candidate symbol mapping -/

/-- A candidate algebraic symbol mapping from the SHG side to the CI side.

The CI real symmetric two-state Hamiltonian is written in splitting
coordinates
$$x=\frac{a-d}{2},\qquad y=b,$$
in which `CI.splittingGap x y = 2 * sqrt (x^2 + y^2)` (`CI.gap_eq_splittingGap`).
The SHG side carries the propagation length `L`; a bridge reads the CI
detuning and coupling as polynomial functions of `L`.  The field `scale` is
the candidate proportionality constant between the CI gap squared and the SHG
intensity.

This structure is a *candidate* mapping only: neither Theory Card asserts any
such identification. -/
structure CandidateBridge where
  /-- The CI detuning `x = (a - d)/2` as a polynomial function of `L`. -/
  detuning : Polynomial ℝ
  /-- The CI coupling `y = b` as a polynomial function of `L`. -/
  coupling : Polynomial ℝ
  /-- Candidate proportionality constant between the CI gap squared and the
  SHG intensity. -/
  scale : ℝ

namespace CandidateBridge

/-- The detuning value at propagation length `L`. -/
def detuningAt (B : CandidateBridge) (L : ℝ) : ℝ := B.detuning.eval L

/-- The coupling value at propagation length `L`. -/
def couplingAt (B : CandidateBridge) (L : ℝ) : ℝ := B.coupling.eval L

/-- The CI splitting gap along the bridge.  This is the left-hand side of
every candidate identification in the proportional bridge class. -/
def gapAt (B : CandidateBridge) (L : ℝ) : ℝ :=
  CI.splittingGap (B.detuningAt L) (B.couplingAt L)

end CandidateBridge

/-- **Proportional bridge premise (C2).**  Along a candidate algebraic
mapping, the square of the CI gap equals a nonzero multiple of the SHG
intensity at every propagation length.

This is the exact cross-theory identification that a `mathematicalCoincidence`
verdict would have to certify.  It is not an assumption of the artifact: it is
the hypothesis that `ChemRelation.no_proportional_bridge` refutes inside the
declared candidate space. -/
def ProportionalIdentification (B : CandidateBridge) (η I1 dk : ℝ) : Prop :=
  ∀ L : ℝ, B.gapAt L ^ 2 = B.scale * SHG.shgIntensity η I1 L dk

/-- **Bridge premise (C2), packaged with a nonzero scale.**  A relation
verdict of "the two laws coincide up to a scale" would require this predicate.
-/
def BridgePremise (B : CandidateBridge) (η I1 dk : ℝ) : Prop :=
  B.scale ≠ 0 ∧ ProportionalIdentification B η I1 dk

/-- **Zero-locus bridge premise (C3).**  Along a candidate algebraic mapping,
the CI gap vanishes exactly where the SHG intensity vanishes. -/
def ZeroLocusIdentification (B : CandidateBridge) (η I1 dk : ℝ) : Prop :=
  ∀ L : ℝ, B.gapAt L = 0 ↔ SHG.shgIntensity η I1 L dk = 0

end ChemRelation
