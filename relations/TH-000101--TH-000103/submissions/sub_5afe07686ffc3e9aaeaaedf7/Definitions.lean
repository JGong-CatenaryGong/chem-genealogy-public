/-
  ChemRelation — relation between TH-000101 (Kramers–Kronig causal optical-response
  relations, namespace `KKR`) and TH-000103 (Phase-matched second-harmonic generation,
  namespace `SHG`).

  Definitions module: the bridge premise, the symbol mapping between the two cards,
  and the two concrete susceptibilities used as the witness and as the exclusion point.

  Both sides enter through the source-annotated interface copies
  `Proofs/LeftInterface.lean` (TH-000101, submission `sub_750224b48ef20fea4fc9a82f`)
  and `Proofs/RightInterface.lean` (TH-000103, submission `sub_e1aa5cc317e3da144baede88`).
  Declaration names and signatures of both sides are used unchanged.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 0

noncomputable section

namespace ChemRelation

open Filter MeasureTheory intervalIntegral Complex

/-! ### Bridge premise B1 — the right card's lossless regime on the left card's response -/

/-- **Bridge premise B1 (lossless regime).**

The right card (TH-000103) states its intensity law «for a lossless second-order
medium» and declares that «the result fails when pump depletion, **absorption**,
temporal walk-off, or spatial beam reshaping becomes significant».  The left card
(TH-000101) names the imaginary part `χ''` of the susceptibility on real frequencies
the **absorption part** (`KKR.Susceptibility.chi_im`, assumption `A_DECOMP`).

`losslessRegime χ` is the reading of the right card's lossless regime on the left
card's response: the absorption part vanishes at every real frequency.  Neither card
states this identification; it is kept as an explicit hypothesis everywhere and is
never hidden inside a definition of either side. -/
def losslessRegime (χ : KKR.Susceptibility) : Prop :=
  ∀ ω : ℝ, χ.chi_im ω = 0

/-- The **joint regime** of the two cards: a susceptibility that lies in the left
card's model class (it satisfies the bare Kramers–Kronig relations `KKR.BareKramersKronig`)
and that is read as a lossless medium in the sense of the right card (bridge B1). -/
structure bridgePremise (χ : KKR.Susceptibility) : Prop where
  /-- Bridge B1: the right card's lossless regime. -/
  lossless : losslessRegime χ
  /-- The left card's bare Kramers–Kronig relations. -/
  bareKK : KKR.BareKramersKronig χ

/-! ### Symbol mapping -/

/-- The right card's wave-vector mismatch `Δk = k₂ - 2k₁`, used through the right
card's own definition `SHG.deltaK`. -/
def mismatchOf (k1 k2 : ℝ) : ℝ := SHG.deltaK k1 k2

/-- The right card's phase-matching condition `Δk = 0`. -/
def phaseMatched (k1 k2 : ℝ) : Prop := mismatchOf k1 k2 = 0

/-! ### Concrete susceptibilities: the witness and the exclusion point -/

/-- The **trivial (vacuum-like) causal response**: `χ ≡ 0` on the whole complex
frequency plane, with vanishing dispersion part and vanishing absorption part.  It is
the concrete witness that the joint regime of the two cards is non-empty. -/
def zeroSusceptibility : KKR.Susceptibility where
  chi := fun _ => 0
  chi_re := fun _ => 0
  chi_im := fun _ => 0
  chi_ofReal := by intro ω; simp

/-- A **lossless medium with nonzero constant dispersion**: `χ' ≡ 1`, `χ'' ≡ 0`.  This
is the naive reading of the right card's «lossless medium» as a medium that still has a
refractive index; it is the exclusion point refuted by the left card. -/
def constDispersionSusceptibility : KKR.Susceptibility where
  chi := fun _ => 1
  chi_re := fun _ => 1
  chi_im := fun _ => 0
  chi_ofReal := by intro ω; simp

end ChemRelation
