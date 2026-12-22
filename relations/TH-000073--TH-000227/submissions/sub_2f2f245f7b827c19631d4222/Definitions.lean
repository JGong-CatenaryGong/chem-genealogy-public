import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Bridge definitions for the KS-DFT / adiabatic-connection relation

This module defines the explicit interface bridge between the accepted
`TH-000073` Kohn–Sham formalization (`KSDFT`) and the accepted `TH-000227`
adiabatic-connection formalization (`ChemLean.ACHYB`).  The bridge is a
conditional object: it records a left self-consistent Kohn–Sham data set, a
right density-fixed adiabatic-connection path, a density/state decoding, and
the identification of the left exchange–correlation functional value with the
right exchange–correlation path integral.  None of these identifications is
derived from either interface alone.
-/

namespace ChemRelation

open ChemLean.ACHYB

/-- A conditional bridge between a single Kohn–Sham data set on the left and
an adiabatic-connection path on the right.

The fields `density_compat`, `endpoint_state`, and `xc_matches` are the
bridge premises B1--B3.  They are explicit fields rather than theorems because
neither accepted artifact proves the required v-representability, path
existence, or functional identification.  The left self-consistency field
`hsc` is exactly the hypothesis of the left main theorem; it is not claimed to
imply the right path's minimizer field. -/
structure KSACBridge where
  /-- The right adiabatic-connection path. -/
  P : ChemLean.ACHYB.AdiabaticConnectionPath
  /-- Number of occupied Kohn–Sham orbitals. -/
  n : ℕ
  /-- Left kinetic operator acting on orbitals. -/
  lap : KSDFT.Orbital → KSDFT.Orbital
  /-- Left external potential. -/
  ext : KSDFT.Density
  /-- Left Hartree potential map. -/
  vj : KSDFT.Density → KSDFT.Density
  /-- Left exchange–correlation potential map. -/
  vxc : KSDFT.Density → KSDFT.Density
  /-- Left density used in the self-consistent equations. -/
  rho : KSDFT.Density
  /-- Left occupied orbitals. -/
  orb : Fin n → KSDFT.Orbital
  /-- Left orbital eigenvalues. -/
  eps : Fin n → ℝ
  /-- Left self-consistency hypothesis. -/
  hsc : KSDFT.selfConsistent lap ext vj vxc rho orb eps
  /-- Left noninteracting kinetic-energy density functional. -/
  kin : KSDFT.Density → ℝ
  /-- Left classical Coulomb density functional. -/
  hartree : KSDFT.Density → ℝ
  /-- Left exchange–correlation density functional. -/
  xc : KSDFT.Density → ℝ
  /-- B1: map a left density into the right model's abstract density type. -/
  toRightDensity : KSDFT.Density → P.Density
  /-- B2: decode a right path state into left occupied orbitals. -/
  decode : P.State → Fin n → KSDFT.Orbital
  /-- B1: the mapped left density is the right path's fixed reference density. -/
  density_compat : toRightDensity rho = P.referenceDensity
  /-- B2: the zero-coupling right ground state decodes to the left orbitals. -/
  endpoint_state : decode (P.groundState 0) = orb
  /-- B3: the left exchange–correlation functional value is the right path
  exchange–correlation integral. -/
  xc_matches : xc rho = ChemLean.ACHYB.xcEnergy P

/-- The bundled bridge premises B1--B3. -/
def bridgePremise (B : KSACBridge) : Prop :=
  B.xc B.rho = ChemLean.ACHYB.xcEnergy B.P ∧
    B.toRightDensity B.rho = B.P.referenceDensity ∧
      B.decode (B.P.groundState 0) = B.orb

theorem bridgePremise_holds (B : KSACBridge) : bridgePremise B :=
  ⟨B.xc_matches, B.density_compat, B.endpoint_state⟩

/-- Symbol mapping for densities: left `KSDFT.Density` to right `P.Density`. -/
def mapDensity (B : KSACBridge) : KSDFT.Density → B.P.Density :=
  B.toRightDensity

/-- Symbol mapping for states: right `P.State` to left orbital families. -/
def mapState (B : KSACBridge) : B.P.State → (Fin B.n → KSDFT.Orbital) :=
  B.decode

/-- Symbol mapping for the exchange–correlation scalar: the left functional
evaluated at `rho` is identified with the right path integral `xcEnergy`. -/
noncomputable def mapXcValue (B : KSACBridge) : ℝ :=
  B.xc B.rho

/-- The corresponding right-hand scalar `E_xc = ∫₀¹ W_λ dλ`. -/
noncomputable def mapXcEnergy (B : KSACBridge) : ℝ :=
  ChemLean.ACHYB.xcEnergy B.P

end ChemRelation
