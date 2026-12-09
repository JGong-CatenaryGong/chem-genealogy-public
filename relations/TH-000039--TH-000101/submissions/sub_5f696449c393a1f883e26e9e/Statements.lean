/-
  ChemLean relation task — statements.

  Main declaration: `ChemRelation.Result` (proved in `Proofs.lean`).

  The statement records, inside the declared candidate space (constant offsets
  of the "upper / real" component), that

  * the left interface is offset-invariant (`LeftOffsetInvariance`, a restatement
    of `StokesShift.genericShift_offset_invariant`, with `StokesShift.stokesShift`
    equal to `2λ` for every `e00`);
  * the right interface is offset-rigid: for any susceptibility satisfying the
    bare Kramers–Kronig relations, a constant offset of `χ′` preserves them iff
    the offset is zero (`RightOffsetRigidity`);
  * at zero offset nothing is disturbed (`ZeroOffsetBoundary`), and at the
    concrete point `(c, χ) = (1, zeroSusceptibility)` the two frameworks react in
    opposite ways (`ExclusionPoint`, `GaugeDistinguishable`);
  * both interfaces are jointly inhabited (`JointlyConsistent`), so the
    distinction is not an artefact of an empty candidate space.
-/
import Definitions

namespace ChemRelation

/-- (L) Left interface: for arbitrary surfaces, shifting the excited-state
    surface by a constant leaves the two-point Stokes shift unchanged. -/
def LeftOffsetInvariance : Prop :=
  ∀ (S0 S1 : ℝ → ℝ) (c qAbs qEm : ℝ),
    StokesShift.genericShift S0 (upperOffset S1 c) qAbs qEm
      = StokesShift.genericShift S0 S1 qAbs qEm

/-- (L′) Left interface: the declared equal-curvature model has Stokes shift
    `2λ` for every zero–zero energy. -/
def StokesShiftTwoLambda : Prop :=
  ∀ (lam e00 : ℝ), StokesShift.stokesShift lam e00 = 2 * lam

/-- (R) Right interface: given the bare Kramers–Kronig relations, a constant
    offset of the dispersion part preserves them if and only if it is zero. -/
def RightOffsetRigidity : Prop :=
  ∀ (χ : KKR.Susceptibility) (c : ℝ), KKR.BareKramersKronig χ →
    (KKR.BareKramersKronig (dispersionOffset χ c) ↔ c = 0)

/-- Compatibility boundary: the offset operation is continuous at `c = 0`, i.e. a
    vanishing offset leaves the right interface untouched.  Together with
    `RightOffsetRigidity` this pins the failure of the candidate bridge to the
    single point `c ≠ 0`. -/
def ZeroOffsetBoundary : Prop :=
  ∀ (χ : KKR.Susceptibility), KKR.BareKramersKronig χ →
    KKR.BareKramersKronig (dispersionOffset χ 0)

/-- Explicit exclusion point: the zero susceptibility satisfies the
    Kramers–Kronig relations, its unit offset `c = 1` does not, and the left
    interface's shift at `λ = 1` is insensitive to `e00`. -/
def ExclusionPoint : Prop :=
  KKR.BareKramersKronig zeroSusceptibility
    ∧ ¬ KKR.BareKramersKronig (dispersionOffset zeroSusceptibility 1)
    ∧ (∀ e00 : ℝ, StokesShift.stokesShift 1 e00 = StokesShift.stokesShift 1 0)

/-- **Main statement.**  Inside the declared candidate space the left interface
    admits the constant-offset operation as an invariance while the right
    interface forbids every non-zero offset, the boundary case `c = 0` is
    harmless, the exclusion point is inhabited, the two frameworks are thereby
    distinguishable, and both interfaces are jointly consistent. -/
def ResultStatement : Prop :=
  LeftOffsetInvariance ∧ StokesShiftTwoLambda ∧ RightOffsetRigidity
    ∧ ZeroOffsetBoundary ∧ ExclusionPoint ∧ GaugeDistinguishable
    ∧ JointlyConsistent

end ChemRelation
