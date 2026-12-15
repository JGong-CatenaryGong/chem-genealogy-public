import Statements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
open Filter
open scoped Topology

namespace LPB

/-- Explicit positive physical constants with unit values for the witness. -/
def witnessConstants : ChemLean.Kernel.PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- Signed charge numbers of a 1:1 symmetric electrolyte. -/
def witnessZ : Bool → ℤ
  | false => 1
  | true => -1

/-- Explicit 1:1 symmetric electrolyte witness: `ε = 1`, `T = 1`, `n_i∞ = 1`,
`z = +1` for `false` and `z = -1` for `true`. -/
def witnessElectrolyte : Electrolyte Bool where
  constants := witnessConstants
  ε := 1
  ε_pos := by norm_num
  T := 1
  T_pos := by norm_num
  n := fun _ => 1
  n_pos := fun _ => by norm_num
  z := witnessZ
  electroneutral := by
    simp [witnessZ]

lemma witness_charged : witnessElectrolyte.z false ≠ 0 := by
  decide

lemma witness_kappaSq : kappaSq witnessElectrolyte = 2 := by
  unfold kappaSq
  simp [witnessElectrolyte, witnessConstants, witnessZ]
  norm_num

/-- Non-vacuity of the screening and Debye-length theorems on the explicit 1:1
symmetric electrolyte: `κ² = 2`, `κ > 0`, `λ_D > 0`, `κ λ_D = 1`, and bulk
electroneutrality holds. -/
theorem witness_electrolyte_nontrivial :
    kappaSq witnessElectrolyte = 2 ∧
    0 < kappaSq witnessElectrolyte ∧
    0 < kappa witnessElectrolyte ∧
    0 < debyeLength witnessElectrolyte ∧
    kappa witnessElectrolyte * debyeLength witnessElectrolyte = 1 ∧
    (∑ i, (witnessElectrolyte.z i : ℝ) * witnessElectrolyte.n i = 0) := by
  refine ⟨witness_kappaSq, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witness_kappaSq]
    norm_num
  · exact kappa_pos_of_charged witnessElectrolyte false witness_charged
  · exact debyeLength_pos_of_charged witnessElectrolyte false witness_charged
  · exact kappa_mul_debyeLength witnessElectrolyte false witness_charged
  · exact witnessElectrolyte.electroneutral

/-- Non-vacuity of the linearization identity: for the witness electrolyte
`κ² = 2`, so the linearized source at `ψ = 1` is exactly `2`, while at `ψ = 0`
it vanishes; the nonlinear source decomposes into `2 ψ` plus the remainder. -/
theorem witness_linearization_nontrivial :
    linearizedSource witnessElectrolyte 1 = 2 ∧
    linearizedSource witnessElectrolyte 0 = 0 ∧
    (∀ ψ, nonlinearSource witnessElectrolyte ψ =
      kappaSq witnessElectrolyte * ψ + linearizationRemainder witnessElectrolyte ψ) ∧
    (∀ ψ, nonlinearSource witnessElectrolyte ψ =
      2 * ψ + linearizationRemainder witnessElectrolyte ψ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [linearizedSource_eq_kappaSq_mul, witness_kappaSq]
    norm_num
  · exact linearizedSource_zero witnessElectrolyte
  · intro ψ
    exact nonlinearSource_eq_kappaSq_mul_add_remainder witnessElectrolyte ψ
  · intro ψ
    rw [← witness_kappaSq]
    exact nonlinearSource_eq_kappaSq_mul_add_remainder witnessElectrolyte ψ

/-- Non-vacuity of the planar exponential solution: with `ψ0 = 1` the witness
profile has value `1` at `x = 0`, is strictly smaller than `1` at `x = 1`
(nonconstant), and solves the linearized Helmholtz equation. -/
theorem witness_planar_nontrivial :
    planarPotential witnessElectrolyte 1 0 = 1 ∧
    planarPotential witnessElectrolyte 1 1 < 1 ∧
    SatisfiesLinearizedPBE1D witnessElectrolyte (planarPotential witnessElectrolyte 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact planar_solution_boundary witnessElectrolyte 1
  · unfold planarPotential
    have hκ : 0 < kappa witnessElectrolyte :=
      kappa_pos_of_charged witnessElectrolyte false witness_charged
    have harg : -(kappa witnessElectrolyte) < 0 := by linarith
    have hexp := Real.exp_lt_one_iff.mpr harg
    simpa using hexp
  · exact planar_solution_satisfies_helmholtz witnessElectrolyte 1

/-- Non-vacuity of the radial screened Coulomb solution: for the witness
electrolyte and `q = 1`, the Yukawa potential solves the radial linearized
equation, decays at infinity, and is strictly positive at `r = 1`. -/
theorem witness_yukawa_nontrivial :
    SatisfiesLinearizedPBERadial witnessElectrolyte (yukawaPotential witnessElectrolyte 1) ∧
    Tendsto (fun r : ℝ => yukawaPotential witnessElectrolyte 1 r) atTop (𝓝 0) ∧
    0 < yukawaPotential witnessElectrolyte 1 1 := by
  have hκ : 0 < kappa witnessElectrolyte :=
    kappa_pos_of_charged witnessElectrolyte false witness_charged
  refine ⟨?_, ?_, ?_⟩
  · exact yukawa_radial_helmholtz witnessElectrolyte 1
  · exact yukawa_tendsto_zero witnessElectrolyte 1 hκ
  · unfold yukawaPotential screenedCoulomb
    have hscale : 0 < (1 : ℝ) / (4 * Real.pi * witnessElectrolyte.ε) := by
      have hε : witnessElectrolyte.ε = 1 := rfl
      rw [hε]
      positivity
    have hexp : 0 < Real.exp (-(kappa witnessElectrolyte) * 1) / 1 := by
      positivity
    exact mul_pos hscale hexp

/-- Bundled witness: the hypotheses of the main theorem are satisfiable with
nontrivial numerical values `κ² = 2` and nonzero planar and radial profiles. -/
theorem witness_main_bundle :
    kappaSq witnessElectrolyte = 2 ∧
    planarPotential witnessElectrolyte 1 0 = 1 ∧
    planarPotential witnessElectrolyte 1 1 < 1 ∧
    0 < yukawaPotential witnessElectrolyte 1 1 ∧
    SatisfiesLinearizedPBE1D witnessElectrolyte (planarPotential witnessElectrolyte 1) ∧
    SatisfiesLinearizedPBERadial witnessElectrolyte (yukawaPotential witnessElectrolyte 1) := by
  refine ⟨witness_kappaSq, ?_, ?_, ?_, ?_, ?_⟩
  · exact witness_planar_nontrivial.1
  · exact witness_planar_nontrivial.2.1
  · exact witness_yukawa_nontrivial.2.2
  · exact witness_planar_nontrivial.2.2
  · exact witness_yukawa_nontrivial.1

end LPB
