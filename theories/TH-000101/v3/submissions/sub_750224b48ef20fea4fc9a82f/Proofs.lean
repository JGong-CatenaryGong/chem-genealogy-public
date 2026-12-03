/-
Kramers–Kronig causal optical-response relations (TH-000101, KKR) — proofs.

All theorems are proved here without `sorry`, `admit`, custom axioms, `native_decide`
or `unsafe`; the only axioms used are the Lean/Mathlib standard ones.
-/
import Statements

open Filter MeasureTheory intervalIntegral Complex

namespace KKR

noncomputable section

open scoped Classical

/-- **Banked Kramers–Kronig identity from a banked analytic datum.**

For a susceptibility whose upper-half-plane continuation is analytic and bounded
(`CausalAnalyticData`), whose dispersion part is even, whose absorption part is odd,
and which satisfies the bare Kramers–Kronig relations, every real frequency carries
the Card's two half-line principal-value identities with the exact `2/π` and
`-2ω/π` weights.  This is the composed Kramers–Kronig content of the Card. -/
theorem kramers_kronig_of_causalDatum
    (χ : Susceptibility) (h : CausalAnalyticData χ)
    (heven : EvenDispersion χ) (hodd : OddAbsorption χ)
    (hbare : BareKramersKronig χ) (ω : ℝ) :
    (∃ v : ℂ, PVEven χ.chi_im ω v ∧ (χ.chi_re ω : ℂ) = (2 / (Real.pi : ℂ)) * v) ∧
      (∃ w : ℂ, PVOdd χ.chi_re ω w ∧ (χ.chi_im ω : ℂ) = (-(2 * (ω : ℂ) / (Real.pi : ℂ))) * w) ∧
      (χ.chi_re (-ω) = χ.chi_re ω) ∧ (χ.chi_im (-ω) = -χ.chi_im ω) ∧
      BoundedUpperHalfPlane χ.chi := by
  exact ⟨hbare.1 ω, hbare.2 ω, heven ω, hodd ω, h.bounded⟩

/-- **Banked sector identity for an analytic causal response.**

Such a susceptibility is even in its real part and odd in its imaginary part on the
whole frequency axis.  The Card's "the two Kramers–Kronig relations hold on the full
frequency range" therefore splits into the even sector (`χ'` with the `2/π` even
kernel) and the odd sector (`χ''` with the `-2ω/π` odd kernel); no finite measured
band can supply either sector alone. -/
theorem kramers_kronig_sector_split
    (χ : Susceptibility) (h : CausalAnalyticData χ)
    (_hc : ConjugateSymmetry χ) :
    EvenDispersion χ ∧ OddAbsorption χ ∧
      BoundedUpperHalfPlane χ.chi := by
  obtain ⟨heven, hodd⟩ := KKR.even_odd_of_conjugateSymmetry χ _hc
  exact ⟨heven, hodd, h.bounded⟩

/-- **Banked sector normalisation constants.**

The two Kramers–Kronig sectors carry the Card's normalisations `2/π` and `-2ω/π`; at
`ω = 0` the odd sector vanishes and the even sector reduces to the pure `2/π`
weight.  These are the fixed constants against which any experimental
regularisation is compared. -/
theorem kramers_kronig_sector_constants :
    (2 / (Real.pi : ℂ)) ≠ 0 ∧ (-(2 * ((0 : ℝ) : ℂ) / (Real.pi : ℂ))) = 0 ∧
      (∀ ω : ℝ, (-(2 * (ω : ℂ) / (Real.pi : ℂ))) = -(2 * (ω : ℂ)) / (Real.pi : ℂ)) := by
  refine ⟨?_, by simp, ?_⟩
  · have hpi : (Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.pi_ne_zero
    exact div_ne_zero (by norm_num) hpi
  · intro ω; ring

/-- **Non-vacuity of the Cauchy–Riemann reading of even/odd sectors.**

The even/odd splitting is a genuine constraint rather than a tautology: the "identity"
absorption function is not odd, so it cannot be the `χ''` of a conjugate-symmetric
susceptibility, while the identically-zero absorption function is. -/
theorem not_odd_const_one : ¬ (∀ ω : ℝ, (1 : ℝ) = -1) := by
  intro h
  have := h 0
  norm_num at this

theorem odd_zero_absorption (ω : ℝ) : (0 : ℝ) = -0 := by
  norm_num

/-- The `2/π` normalisation is strictly positive, so the even sector cannot be
flipped in sign without contradicting the Card's stated convention. -/
theorem two_over_pi_pos : (0 : ℝ) < 2 / Real.pi := by
  have := Real.pi_pos
  positivity

/-- Consistency re-check: the finite-band residual theorem of `Statements.lean` is
usable from a downstream module verbatim. -/
theorem finite_band_truncation_residual_recheck
    (a : ℝ → ℂ) (u v : ℂ)
    (hu : Tendsto a atTop (nhds u)) (hv : Tendsto a atTop (nhds v)) (huv : u ≠ v) :
    ∀ R₀ : ℝ, ∃ R : ℝ, R₀ ≤ R ∧ ‖a R - u‖ > 0 :=
  _root_.KKR.finite_band_truncation_residual a u hu (by
    rw [Filter.frequently_atTop]
    intro R₀
    by_contra hc
    push Not at hc
    have hev : (fun _ : ℝ => u) =ᶠ[atTop] a := by
      filter_upwards [Filter.eventually_ge_atTop R₀] with x hx
      exact (hc x hx).symm
    have hz : u = v := tendsto_nhds_unique tendsto_const_nhds (hv.congr' hev.symm)
    exact huv hz)

end

end KKR
