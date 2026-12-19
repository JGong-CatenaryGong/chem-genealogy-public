import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Bridge definitions for TH-000209 (left) and TH-000221 (right)

Left theory (TH-000209, `FOCK`): finite-mode fermionic Fock algebra over the
real Fock space `FOCK.Fock K = Occ K → ℝ` with the Jordan–Wigner sign
convention.

Right theory (TH-000221, `EXF`): exact factorization of an electron–nuclear
state, formalized over an arbitrary complex normed space `E` indexed by an
arbitrary type `ι`, with marginal density `EXF.marginalDensity Ψ = ‖Ψ‖ ^ 2`.

The bridge is a symbol map, not an identification of the two model classes:

* `ChemRelation.FockC K` — the complexification of the left Fock space, with the
  `ℓ²` norm `PiLp 2`.  This is the right theory's electronic space instance.
* `ChemRelation.ofFock` — maps a left real Fock state `f` to the complex
  electronic state `n ↦ (f n : ℂ)`.
* `ChemRelation.basisFamily` — maps the left occupation basis to the right
  theory's indexed family, with occupation patterns as the index type `ι`.
* `ChemRelation.bridgePremise` — the explicit bridge hypothesis of the
  composition: the mapped state is non-nodal in the right theory's sense
  (`ofFock f ≠ 0`, equivalently `EXF.marginalDensity (ofFock f) ≠ 0`).

The bridge premise is retained as an explicit hypothesis of
`ChemRelation.Result`; it is proved equivalent to the left condition `f ≠ 0`
in `ChemRelation.bridgePremise_iff` and is discharged on the concrete witness.
-/

noncomputable section

namespace ChemRelation

open WithLp

/-- **Electronic space instance.** The complexification of the left Fock space
`FOCK.Fock K = Occ K → ℝ`, equipped with the `ℓ²` norm, so that the right
theory's `EXF.marginalDensity Ψ = ‖Ψ‖ ^ 2` becomes the coordinate sum
`∑ n, |Ψ n| ^ 2` used by the left normalization statement
`FOCK.vacuum_normalized`. -/
abbrev FockC (K : ℕ) := PiLp 2 (fun _ : FOCK.Occ K => ℂ)

/-- **Symbol map (left state → right electronic state).** A left real Fock
state `f` is sent to the complex electronic state with the same amplitudes.
No claim is made that every complex state arises this way. -/
def ofFock {K : ℕ} (f : FOCK.Fock K) : FockC K :=
  toLp 2 (fun n => (f n : ℂ))

/-- **Symbol map (left index type → right index type).** The right theory
indexes nuclear configurations and time by an arbitrary type `ι`; in the
composition the left occupation patterns `FOCK.Occ K` play that role. -/
abbrev FockIndex (K : ℕ) : Type := FOCK.Occ K

/-- **Symbol map (left basis → right family).** The left occupation basis
states `FOCK.fockBasis n` give the right theory's indexed family of electronic
states. -/
def basisFamily (K : ℕ) : FockIndex K → FockC K :=
  fun n => ofFock (FOCK.fockBasis n)

/-- **Bridge premise of the composition.** The mapped left state is a non-nodal
electronic state of the right theory, i.e. `ofFock f ≠ 0`, equivalently
`EXF.marginalDensity (ofFock f) ≠ 0` by `EXF.marginalDensity_eq_zero_iff`.
This is the right theory's own non-nodal hypothesis (TH-000221, A2),
transported through `ofFock`; it is not derivable from the left algebra. -/
def bridgePremise {K : ℕ} (f : FOCK.Fock K) : Prop :=
  ofFock f ≠ 0

end ChemRelation
