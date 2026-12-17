import Definitions
import Statements
import Proofs

/-!
# Conditional composition: Frenkel bright/dark selection and photon-counting
quantum yield (TH-000240 vs TH-000232)

This artifact establishes a conditional composition between two accepted
theories:

* left `FRENKEL2` (TH-000240, `sub_d9eb3bd365363935ca307d12`): the pure
  two-site Frenkel exciton with `H = [[E,J],[J,E]]`, eigenstates `|±⟩`,
  transition dipoles `μ_±`, and the radiative-rate law `k_rad = κ|μ|²`.  For
  parallel dipoles the `+` state is bright (`|μ_+|² = 2|μ|²`) and the `-` state
  is dark; for antiparallel dipoles the labels are exchanged.  Hence the bright
  radiative rate is twice the monomer rate and the dark rate is zero.
* right `PHOTONQY` (TH-000232, `sub_f0e9b14af6e063dd9a1c63b4`): one
  homogeneous prompt emitting state with `N0 > 0`, `kr > 0`, `knr ≥ 0`,
  `N(t) = N0 exp(-(kr+knr)t)`, lifetime `τ = (kr+knr)⁻¹`, photon count
  `N_γ = N0 kr/(kr+knr)`, and photon-counting quantum yield
  `Φ = kr/(kr+knr) = kr τ`.

The bridge identifies the right radiative rate `kr` with the left bright-channel
rate `brightRate κ μ = 2κ|μ|²` (and separately with the monomer reference
`monomerRef κ μ = κ|μ|²`), adds a homogeneous nonradiative rate `knr ≥ 0` which
is absent from the left interface, and applies the right single-state model to
one selected exciton eigenchannel at a time with no population transfer between
`|+⟩` and `|-⟩`.  Under `κ > 0`, `|μ|² > 0`, `N0 > 0`, `knr ≥ 0` the main
result `ChemRelation.Result` proves:

* the left parallel selection law and `brightRate = 2*monomerRef`,
  `darkRate = 0`;
* `Φ_bright = brightRate/(brightRate + knr)`,
  `Φ_monomer = monomerRef/(monomerRef + knr)`, `Φ_dark = 0`;
* `Φ_monomer ≤ Φ_bright`, with strict inequality exactly when `knr > 0`;
* at `knr = 0` both ideal yields equal `1` (the factor-of-two enhancement is
  invisible), while `Φ_dark = 0` remains distinguishable;
* the right identities at the bright channel: `Φ = kr τ`,
  `N_γ = N0 kr/(kr+knr)`, `kr = Φ/τ`;
* the exact difference formula
  `Φ_bright - Φ_monomer =
    monomerRef * knr/((brightRate + knr)(monomerRef + knr))`;
* the dark channel has `kr = 0` and therefore lies outside the right-hand
  `kr > 0` domain; its yield `0` is the definitional zero-rate value.

The antiparallel orientation is covered by `ChemRelation.Result_antiparallel`:
the bright/dark labels exchange, but the composed yield structure is identical.
The ideal-limit and boundary declarations are `ChemRelation.ideal_limit`,
`ChemRelation.dark_channel_outside_right_domain`,
`ChemRelation.bright_dark_distinguishable`, and
`ChemRelation.monomer_bright_distinguishable`.  Concrete non-vacuity is
established by `ChemRelation.Witness.witness_Result`,
`ChemRelation.Witness.witness_Result_instance`,
`ChemRelation.Witness.witness_ideal_limit`, and
`ChemRelation.Witness.witness_antiparallel`.

The bridge hypotheses are explicit and are not derived from either accepted
artifact.  This is a conditional composition, not an equivalence of the two
theories: beyond the shared radiative-rate dictionary, the left theory has no
time dependence, population, nonradiative channel, or quantum yield, and the
right theory has no exciton eigenstates, dipole selection rules, or Hamiltonian.
-/
