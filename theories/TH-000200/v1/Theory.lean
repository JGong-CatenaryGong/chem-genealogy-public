/-
  Entry module for TH-000200: Rigid Rotor and Rotational Energy Spectrum (v1).

  刚性转子与转动能谱（TH-000200）入口模块。

  Main results:
  * `ROTOR.RigidRotor.energy_step`:
      E_{J+1} - E_J = 2B(J+1) for B = ħ²/(2I).
  * `ROTOR.RigidRotor.energy_strictMono`:
      the rotational energy spectrum is strictly increasing in J.
  * `ROTOR.RigidRotor.degeneracy_eq`:
      the level J has 2J+1 magnetic substates m_J = -J,...,J.
  * `ROTOR.RigidRotor.absorptionWavenumber_eq`:
      the J → J+1 absorption line has wavenumber ν̃_J = 2 B̃ (J+1).
  * `ROTOR.RigidRotor.line_spacing` and `ROTOR.RigidRotor.line_spacing_uniform`:
      successive absorption lines are separated by 2 B̃.
  * `ROTOR.RigidRotor.absorption_allowed_iff`:
      under the ΔJ = ±1 electric-dipole rule, upward allowed transitions are
      exactly J → J+1.
  * `ROTOR.RigidRotor.spectrum_summary`:
      bundled main theorem combining positivity of B and B̃, level degeneracy,
      energy-step formula, strict monotonicity, transition wavenumber and
      uniform line spacing.
-/
import Statements
import Proofs
