import Statements
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# ChemRelation — proofs

`ChemRelation.Result` composes TH-000224's `SGM.globalMin_isSCF` /
`SGM.globalMin_gradSq_zero` with TH-000227's
`ChemLean.ACHYB.correlationEnergy_eq_integral_ee_sub_zeroCoupling` across the
explicit bridge premise `ChemRelation.bridgePremise`, transferring the path's
`groundState_minimizes` at `λ = 1` into SGM global minimality along the
bridging bijection.
-/

namespace ChemRelation

open MeasureTheory Set
open scoped Interval BigOperators

/-- **Primary theorem — conditional composition of TH-000224 and TH-000227.**
Under the explicit bridge premise `bridgePremise M P`, the fully interacting
ground state of the path pulls back to a global energy minimum `κ₁` of the
orbital model, which is therefore an SCF stationary point with vanishing
squared gradient, while the correlation energy of the path is simultaneously
given by the exact endpoint-subtraction integral. -/
theorem Result : ResultStatement := by
  intro K M P hbridge
  obtain ⟨f, hf_bij, hadm_f, hE⟩ := hbridge
  -- pull the λ = 1 ground state back along the bridging bijection
  obtain ⟨κ₁, hκ₁⟩ := hf_bij.2 (P.groundState 1)
  have hglob : SGM.IsGlobalMin M κ₁ := by
    intro κ'
    have hle := P.groundState_minimizes 1 (by norm_num) (f κ') (hadm_f κ')
    rw [hE κ₁, hκ₁, hE κ']
    exact hle
  exact ⟨κ₁, hglob, SGM.globalMin_isSCF M κ₁ hglob, SGM.globalMin_gradSq_zero M κ₁ hglob,
    ChemLean.ACHYB.correlationEnergy_eq_integral_ee_sub_zeroCoupling P⟩

/-- Left scope boundary: `J = 0` at an SCF saddle that is not an energy
minimum (from `SGM.witness`, components 4, 8, 6). -/
theorem left_boundary : LeftBoundaryStatement := by
  obtain ⟨-, -, -, h4, -, h6, -, h8, -, -, -, -, -, -, -⟩ := SGM.witness
  exact ⟨h4, h8, h6⟩

/-- Right scope boundary: `linearWitness` separates the exact
exchange–correlation integral from the correlation integral. -/
theorem right_boundary : RightBoundaryStatement :=
  ChemLean.ACHYB.linearWitness_xcEnergy_ne_correlationEnergy

/-- Nonemptiness witness: the shifted quadratic orbital model and the
moving-minimizer adiabatic path satisfy the bridge premise, and the composed
conclusions hold on them with correlation energy `E_c = 1/6`. -/
theorem witness_instance : WitnessStatement := by
  refine ⟨⟨fun κ => κ 0, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨fun _ => 1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- the coordinate map `κ ↦ κ₀` on `Fin 1 → ℝ` is injective
    intro a b h
    funext i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]
    exact h
  · -- it is surjective
    intro ψ
    exact ⟨fun _ => ψ, rfl⟩
  · -- every pulled-back state is admissible (`admissible := fun _ => True`)
    intro κ
    trivial
  · -- energy identification: `(κ₀ − 1)²/2 + 3/2 = energyAt shiftPath 1 κ₀`
    intro κ
    change ((κ 0 - 1) ^ 2 / 2 + 3 / 2) =
      (0 : ℝ) + 1 * ((κ 0) ^ 2 / 2 + 2) + -(1 * 1 * (κ 0))
    ring
  · -- `κ₀ = 1` is a global minimum of the shifted quadratic energy
    intro κ'
    have hnn : (0 : ℝ) ≤ (κ' 0 - 1) ^ 2 / 2 := by positivity
    change ((1 : ℝ) - 1) ^ 2 / 2 + 3 / 2 ≤ (κ' 0 - 1) ^ 2 / 2 + 3 / 2
    linarith
  · -- it is an SCF stationary point: `G = 0` there
    funext i
    change ((1 : ℝ) - 1) = 0
    norm_num
  · -- the squared gradient vanishes there
    rw [SGM.gradSq, Fin.sum_univ_one]
    change ((1 : ℝ) - 1) ^ 2 = 0
    norm_num
  · -- the correlation energy is the nonzero exact integral `∫₀¹ λ²/2 = 1/6`
    rw [ChemLean.ACHYB.correlationEnergy_eq_integral_ee_sub_zeroCoupling]
    have hcongr :
        (∫ lam in (0 : ℝ)..1,
            (ChemLean.ACHYB.couplingEE shiftPath lam -
              ChemLean.ACHYB.couplingEE shiftPath 0)) =
          ∫ lam in (0 : ℝ)..1, lam ^ 2 / 2 := by
      apply intervalIntegral.integral_congr
      intro lam _
      change ((lam : ℝ) ^ 2 / 2 + 2) - ((0 : ℝ) ^ 2 / 2 + 2) = lam ^ 2 / 2
      ring
    rw [hcongr]
    rw [show (fun lam : ℝ => lam ^ 2 / 2) = fun lam => (1 / 2) * lam ^ 2 by
      funext lam
      ring]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  · -- the integral form of the correlation energy on the witness path
    exact ChemLean.ACHYB.correlationEnergy_eq_integral_ee_sub_zeroCoupling shiftPath

end ChemRelation
