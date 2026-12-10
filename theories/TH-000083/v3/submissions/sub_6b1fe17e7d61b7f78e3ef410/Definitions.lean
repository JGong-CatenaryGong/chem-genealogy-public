/-
  ChemLean — Zero-Differential-Overlap semiempirical methods (TH-000083).

  Shared definitions for the zero-differential-overlap (ZDO) / neglect-of-
  diatomic-differential-overlap (NDDO) formalization.

  A two-electron integral table is a real-valued function
  `I : AO → AO → AO → AO → ℝ` written in chemist's notation
  `I μ ν κ σ = (μν|κσ)`.  The ZDO approximation replaces the integral by
  zero whenever a differential overlap `φ_μ φ_ν` with `μ ≠ ν` occurs; the
  NDDO approximation does the same only for index pairs belonging to
  different atoms.  Both are instances of the generic truncation
  `truncate keep`, which keeps `I μ ν κ σ` exactly when the pairs `(μ,ν)`
  and `(κ,σ)` are both retained by `keep`.

  The main definitions are:

  * `ChemLean.ZDO.IntegralTable` — the two-electron integral table;
  * `ChemLean.ZDO.truncate` — generic differential-overlap truncation;
  * `ChemLean.ZDO.zdo` — full zero-differential-overlap truncation;
  * `ChemLean.ZDO.cndo` — CNDO, which applies ZDO throughout;
  * `ChemLean.ZDO.nddo` — NDDO, which neglects overlap only between
    different atoms;
  * `ChemLean.ZDO.indo` — INDO, which applies ZDO but retains selected
    one-center exchange integrals;
  * `ChemLean.ZDO.CoulombType`, `AtMostTwoCenters`, `OneCenter`,
    `TwoCenterCoulomb` — the integral classes named by the card;
  * `ChemLean.ZDO.Scheme`, `ChemLean.ZDO.SemiempiricalMethod`,
    `ChemLean.ZDO.MethodModel` — the scheme/method layer (CNDO, INDO,
    NDDO; MNDO, AM1, PM3).

  No numerical value of any semiempirical parameter is fixed by the card;
  the parametrization is represented by the opaque record
  `ChemLean.ZDO.Parametrization`.

  Units: two-electron integrals are carried as real numbers in Hartree
  atomic units ($E_\mathrm{h}$); all theorems are unit-independent.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Mathlib.Basic.Real.Basic
import ChemLean.Kernel.Units

namespace ChemLean.ZDO

/-- A two-electron integral table in chemist's notation:
`IntegralTable μ ν κ σ` is the integral `(μν|κσ)` over the AO basis.  The
card fixes no symmetry or numerical values, so the table is an arbitrary
real-valued function of four AO indices. -/
def IntegralTable (AO : Type*) := AO → AO → AO → AO → ℝ

/-- Unit and reference-state convention for the two-electron integral
table: real-valued integrals in Hartree atomic units, indexed by AOs, with
the zero-differential-overlap truncation as reference scheme. -/
def integralConvention : ChemLean.Kernel.QuantityConvention :=
  { symbol := "(μν|κσ)"
    unit := "Hartree (E_h)"
    reference := "AO-basis two-electron integrals; zero-differential-overlap truncation" }

/-- Generic differential-overlap truncation: the integral `(μν|κσ)` is kept
only when the AO pair `(μ,ν)` and the AO pair `(κ,σ)` are both retained by
the pair predicate `keep`; otherwise it is replaced by zero. -/
def truncate {AO : Type*} (keep : AO → AO → Prop) [DecidableRel keep]
    (I : IntegralTable AO) : IntegralTable AO :=
  fun μ ν κ σ => if keep μ ν ∧ keep κ σ then I μ ν κ σ else 0

/-- Full zero-differential-overlap (ZDO) truncation: the differential
overlap `φ_μ φ_ν` is set to zero whenever `μ ≠ ν`, i.e. an integral is kept
only when `μ = ν` and `κ = σ`. -/
def zdo {AO : Type*} [DecidableEq AO] (I : IntegralTable AO) : IntegralTable AO :=
  truncate (fun μ ν : AO => μ = ν) I

/-- CNDO applies ZDO throughout: the CNDO integral table is the full-ZDO
truncation of the parent table. -/
def cndo {AO : Type*} [DecidableEq AO] (I : IntegralTable AO) : IntegralTable AO :=
  zdo I

/-- NDDO truncation: differential overlap is neglected only when the two AO
indices belong to different atoms.  An integral is kept exactly when
`atom μ = atom ν` and `atom κ = atom σ`. -/
def nddo {AO Atom : Type*} [DecidableEq Atom] (atom : AO → Atom)
    (I : IntegralTable AO) : IntegralTable AO :=
  truncate (fun μ ν : AO => atom μ = atom ν) I

/-- A two-electron integral is Coulomb-type when each charge distribution is
a single AO: `(μμ|κκ)`, i.e. `μ = ν` and `κ = σ`. -/
@[reducible] def CoulombType {AO : Type*} (μ ν κ σ : AO) : Prop :=
  μ = ν ∧ κ = σ

/-- The four AO indices lie on at most two atoms: the pair `(μ,ν)` is on one
atom and the pair `(κ,σ)` is on one atom.  This is the class of one- and
two-center integrals retained by NDDO. -/
@[reducible] def AtMostTwoCenters {AO Atom : Type*} (atom : AO → Atom)
    (μ ν κ σ : AO) : Prop :=
  atom μ = atom ν ∧ atom κ = atom σ

/-- All four AO indices lie on the same atom (a one-center integral). -/
@[reducible] def OneCenter {AO Atom : Type*} (atom : AO → Atom) (μ ν κ σ : AO) : Prop :=
  atom μ = atom ν ∧ atom κ = atom σ ∧ atom μ = atom κ

/-- A two-center Coulomb integral: a Coulomb-type integral `(μμ|κκ)` whose
two charge distributions sit on different atoms. -/
@[reducible] def TwoCenterCoulomb {AO Atom : Type*} (atom : AO → Atom)
    (μ ν κ σ : AO) : Prop :=
  μ = ν ∧ κ = σ ∧ atom μ ≠ atom κ

/-- An exchange position selected by `X`: the integral `(μν|μν)` whose AO
pair `(μ,ν)` belongs to the selection `X`. -/
@[reducible] def IsExchangePosition {AO : Type*} (X : AO → AO → Prop)
    (μ ν κ σ : AO) : Prop :=
  X μ ν ∧ κ = μ ∧ σ = ν

/-- The selection predicate `X` of INDO consists of one-center exchange
pairs: every selected pair lies on one atom and consists of two distinct
AOs. -/
def OneCenterExchangeSelection {AO Atom : Type*} (atom : AO → Atom)
    (X : AO → AO → Prop) : Prop :=
  ∀ μ ν, X μ ν → atom μ = atom ν ∧ μ ≠ ν

/-- INDO truncation: full ZDO, except that selected one-center exchange
integrals `(μν|μν)` with `X μ ν` are retained. -/
def indo {AO : Type*} [DecidableEq AO] (X : AO → AO → Prop) [DecidableRel X]
    (I : IntegralTable AO) : IntegralTable AO :=
  fun μ ν κ σ =>
    if μ = ν ∧ κ = σ then I μ ν κ σ
    else if X μ ν ∧ κ = μ ∧ σ = ν then I μ ν κ σ
    else 0

/-- The integral-neglect scheme of a semiempirical method. -/
inductive Scheme where
  | CNDO
  | INDO
  | NDDO
  deriving DecidableEq, Repr

namespace Scheme

/-- The integral truncation attached to a scheme.  INDO additionally needs
its exchange selection `X`; CNDO is full ZDO and NDDO is atom-blocked ZDO. -/
def truncate {AO Atom : Type*} [DecidableEq AO] [DecidableEq Atom]
    (atom : AO → Atom) (X : AO → AO → Prop) [DecidableRel X] :
    Scheme → IntegralTable AO → IntegralTable AO
  | Scheme.CNDO, I => cndo I
  | Scheme.INDO, I => indo X I
  | Scheme.NDDO, I => nddo atom I

end Scheme

/-- The semiempirical methods named by the card. -/
inductive SemiempiricalMethod where
  | MNDO
  | AM1
  | PM3
  deriving DecidableEq, Repr

namespace SemiempiricalMethod

/-- The integral-neglect scheme used by each named method. -/
def scheme : SemiempiricalMethod → Scheme
  | SemiempiricalMethod.MNDO => Scheme.NDDO
  | SemiempiricalMethod.AM1 => Scheme.NDDO
  | SemiempiricalMethod.PM3 => Scheme.NDDO

end SemiempiricalMethod

/-- The experimentally fitted part of a semiempirical method.  The card
states that the remaining integrals are parametrized against experimental
data but fixes no numerical values, so only the fit provenance is recorded. -/
structure Parametrization where
  fittedToExperiment : Bool

/-- A semiempirical method: an integral-neglect scheme together with the
opaque parametrization of the retained integrals. -/
structure MethodModel where
  scheme : Scheme
  parametrization : Parametrization

/-- MNDO uses NDDO with experimentally fitted parameters. -/
def mndo : MethodModel := ⟨Scheme.NDDO, ⟨true⟩⟩

/-- AM1 uses NDDO with experimentally fitted parameters. -/
def am1 : MethodModel := ⟨Scheme.NDDO, ⟨true⟩⟩

/-- PM3 uses NDDO with experimentally fitted parameters. -/
def pm3 : MethodModel := ⟨Scheme.NDDO, ⟨true⟩⟩

end ChemLean.ZDO
