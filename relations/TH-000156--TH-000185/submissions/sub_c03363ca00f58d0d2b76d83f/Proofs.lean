import Statements
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Field

/-!
# ChemRelation — proofs

The proofs combine `CCR.heisenberg_of_ccr` with the explicit Morse spacing
definition.  The only analytic input beyond the endpoint interfaces is the
elementary limit `c / D_e → 0` as `D_e → ∞` and the algebraic equality
`2 ω (ħ/2) = ħ ω`.
-/

noncomputable section

namespace ChemRelation

open scoped ComplexInnerProductSpace ComplexConjugate

open CCR MORSE
open Filter Topology

/-- Algebraic decomposition of the Morse adjacent spacing into its harmonic
value minus the anharmonic correction. -/
lemma spacing_decomp (hbar omega De : ℝ) (v : ℕ) (hDe : De ≠ 0) :
    MORSE.spacing hbar omega De v =
      hbar * omega - (hbar * omega) ^ 2 * ((v : ℝ) + 1) / (2 * De) := by
  unfold MORSE.spacing MORSE.anharmonicity
  field_simp [hDe]
  ring

/-- As `D_e → ∞`, every Morse adjacent spacing converges to `ħ ω`. -/
theorem spacing_tendsto_harmonic : spacingTendstoStatement := by
  intro hbar omega v
  let c : ℝ := (hbar * omega) ^ 2 * ((v : ℝ) + 1) / 2
  have hdiv : Tendsto (fun De : ℝ => c / De) atTop (𝓝 0) := by
    simpa using (Filter.Tendsto.div_atTop (tendsto_const_nhds (x := c)) tendsto_id)
  have hlim : Tendsto (fun De : ℝ => hbar * omega - c / De) atTop
      (𝓝 (hbar * omega - 0)) := tendsto_const_nhds.sub hdiv
  rw [sub_zero] at hlim
  have heq : (fun De : ℝ => MORSE.spacing hbar omega De v) =ᶠ[atTop]
      (fun De : ℝ => hbar * omega - c / De) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with De hDe
    rw [spacing_decomp hbar omega De v hDe.ne']
    dsimp [c]
    field_simp [hDe.ne']
  exact Tendsto.congr' heq.symm hlim

/-- `[ħ] + [ω] = [energy]` using the shared kernel dimension conventions. -/
theorem dimensionCompatibility : dimensionCompatibilityStatement := by
  unfold dimensionCompatibilityStatement
  decide

/-- Harmonic-limit Morse gap bound from the left CCR inequality, including the
exact equality characterization at saturation. -/
theorem harmonicGapBound : harmonicGapBoundStatement := by
  intro H _ _ _ A B hA hB ψ hψ hbar omega hhbar homega hCCR
  have hCCR' : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I := hCCR
  have hunc := CCR.heisenberg_of_ccr hA hB hψ hhbar.le hCCR'
  have hωnonneg : 0 ≤ 2 * omega := by linarith
  have hmul := mul_le_mul_of_nonneg_left hunc hωnonneg
  constructor
  · unfold harmonicSpacing
    nlinarith
  · constructor
    · intro heq
      unfold harmonicSpacing at heq
      have h2 := congrArg (fun x : ℝ => x / (2 * omega)) heq
      field_simp [ne_of_gt homega] at h2
      linarith
    · intro hsat
      unfold harmonicSpacing
      rw [hsat]
      ring

/-- Every finite-`D_e` anharmonic spacing is strictly below `ħ ω` for positive
parameters. -/
theorem spacingStrictBelow : spacingStrictBelowStatement := by
  intro hbar omega De v hDe hprod
  have heq := spacing_decomp hbar omega De v hDe.ne'
  have hpos : 0 < (hbar * omega) ^ 2 * ((v : ℝ) + 1) / (2 * De) := by positivity
  unfold harmonicSpacing
  linarith

/-- Composite relation result. -/
theorem Result : ResultStatement :=
  ⟨spacing_tendsto_harmonic, dimensionCompatibility, harmonicGapBound, spacingStrictBelow⟩

/-- Concrete witness: the left sharp two-level equality with `ħ=2`, the harmonic
scale `2ωσ_zσ_y = 2`, and the finite Morse spacing `0` at `D_e=1, v=0`. -/
theorem witness : witnessStatement := by
  have hsharp : CCR.stdDev CCR.zOp CCR.psi * CCR.stdDev CCR.yOp CCR.psi = 1 := by
    have h := CCR.uncertainty_bound_is_sharp.1
    norm_num at h
    exact h
  have hH : harmonicSpacing 2 1 = 2 := by
    unfold harmonicSpacing
    norm_num
  have hEq : 2 * 1 * (CCR.stdDev CCR.zOp CCR.psi * CCR.stdDev CCR.yOp CCR.psi) =
      harmonicSpacing 2 1 := by
    rw [hsharp, hH]
    norm_num
  have hsp : MORSE.spacing 2 1 1 0 = 0 := by
    unfold MORSE.spacing MORSE.anharmonicity
    norm_num
  have hlt : MORSE.spacing 2 1 1 0 < harmonicSpacing 2 1 := by
    rw [hsp, hH]
    norm_num
  exact ⟨hsharp, hH, hEq, hsp, hlt⟩

end ChemRelation
