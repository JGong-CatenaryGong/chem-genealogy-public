/-
  Theory TH-000043 — Nernst Equation (Nernst 方程)
  Statements module: the reported equation, its uniqueness, and the required
  non-triviality checks.

  Reported statement (Theory Card v2, statement_en):
  $E = E^O - \frac{RT}{nF}\ln Q$, where $Q$ is the reaction quotient and
  $n$ is the number of transferred electrons.

  Formalization discipline applied:
  * The main theorem states the reported equation for all real parameters,
    with no added or removed hypotheses; the sign/domain conditions needed
    for the physical reading are explicit hypotheses of auxiliary results.
  * The Theory Card supplies no premises, so the equation is formalized as
    the reported constitutive model; no thermodynamic derivation from
    $\Delta G = -nFE$ is claimed (see report.json, premise_gaps).
-/
import Mathlib
import Definitions

namespace Nernst

/-! ### Main reported statement (TH-000043) -/

/-- **Main statement of TH-000043.** The electrode potential equals the
standard potential minus $\frac{RT}{nF}\ln Q$, for all real parameters; no
hypothesis is added beyond the Theory Card. -/
theorem electrodePotential_eq (E0 R T n F Q : ℝ) :
    electrodePotential E0 R T n F Q = E0 - (R * T) / (n * F) * Real.log Q :=
  rfl

/-- The same reported equation on the domain where the physical reading is
well defined: $Q > 0$ and $nF \ne 0$. This restates the main theorem with
the applicability hypotheses made explicit; it is not an additional
mathematical assumption on the identity itself. -/
theorem electrodePotential_eq_on_domain (E0 R T n F Q : ℝ)
    (_hQ : 0 < Q) (_hnF : n * F ≠ 0) :
    electrodePotential E0 R T n F Q = E0 - (R * T) / (n * F) * Real.log Q :=
  rfl

/-- The Nernst equation is a definite model: a real number `E` satisfies it
if and only if it is exactly the modelled potential `electrodePotential`. -/
theorem satisfiesNernst_iff (E E0 R T n F Q : ℝ) :
    SatisfiesNernst E E0 R T n F Q ↔ E = electrodePotential E0 R T n F Q :=
  Iff.rfl

/-- Two electrode potentials satisfying the Nernst equation with the same
parameters coincide: the equation pins down `E` uniquely. -/
theorem satisfiesNernst_unique {E₁ E₂ E0 R T n F Q : ℝ}
    (h₁ : SatisfiesNernst E₁ E0 R T n F Q)
    (h₂ : SatisfiesNernst E₂ E0 R T n F Q) : E₁ = E₂ := by
  rw [satisfiesNernst_iff] at h₁ h₂
  rw [h₁, h₂]

/-! ### Non-triviality checks (formalization discipline, item 6) -/

/-- The model class is inhabited with non-degenerate, physically admissible
parameters: $R = T = n = F = Q = 1$ (all positive) and $E = E^O = 0$. -/
theorem nontrivial_model_inhabited :
    ∃ E E0 R T n F Q : ℝ,
      0 < R ∧ 0 < T ∧ 0 < n ∧ 0 < F ∧ 0 < Q ∧
        SatisfiesNernst E E0 R T n F Q := by
  refine ⟨0, 0, 1, 1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, zero_lt_one, ?_⟩
  simp [SatisfiesNernst]

/-- The model is not the trivial identity $E = E^O$: with unit constants,
$E^O = 0$ and $Q = e$, the predicted potential is $-1 \ne 0$. -/
theorem nontrivial_not_identically_standard :
    electrodePotential 0 1 1 1 1 (Real.exp 1) = -1 := by
  simp [electrodePotential]

/-- Consequently the predicted potential is not constantly equal to the
standard potential: $E(e) \ne E^O$ for the witness above. -/
theorem nontrivial_deviation :
    electrodePotential 0 1 1 1 1 (Real.exp 1) ≠ 0 := by
  rw [nontrivial_not_identically_standard]
  norm_num

end Nernst
