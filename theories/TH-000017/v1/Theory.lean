/-
ChemGenealogy.Domains.Polymer.FloryHuggins

The dimensionless Flory–Huggins free energy of a monodisperse polymer in an
incompressible lattice, together with its first three composition-derivative
candidates.

The model is
  f(N, chi, phi) = (1 - phi) * log (1 - phi) + (phi / N) * log phi
                    + chi * phi * (1 - phi),
with polymerization degree `N > 0` and polymer volume fraction `0 < phi < 1`.
`chi` is the constant Flory interaction parameter. These are model premises, not
consequences of the calculus statements below.

This module contains only the calculus layer. The critical-point algebra is in
`ChemGenealogy.Domains.Polymer.CriticalAlgebra`.
-/
import Mathlib

namespace ChemGenealogy

namespace Polymer

/-- The dimensionless per-lattice Flory–Huggins free energy. -/
noncomputable def f (N χ φ : ℝ) : ℝ :=
  (1 - φ) * Real.log (1 - φ) + (φ / N) * Real.log φ + χ * φ * (1 - φ)

/-- Candidate first derivative of `f` with respect to the volume fraction. -/
noncomputable def f1 (N χ φ : ℝ) : ℝ :=
  -Real.log (1 - φ) - 1 + (Real.log φ + 1) / N + χ * (1 - 2 * φ)

/-- Candidate second derivative of `f` with respect to the volume fraction. -/
noncomputable def f2 (N χ φ : ℝ) : ℝ :=
  1 / (1 - φ) + 1 / (N * φ) - 2 * χ

/-- Candidate third derivative of `f` with respect to the volume fraction. -/
noncomputable def f3 (N φ : ℝ) : ℝ :=
  1 / (1 - φ) ^ 2 - 1 / (N * φ ^ 2)

/-- The open physical composition domain of the model. The interaction parameter
`chi` is unrestricted at the calculus level. -/
def Admissible (N φ : ℝ) : Prop :=
  0 < N ∧ 0 < φ ∧ φ < 1

/-- The first derivative certificate, local at every admissible composition. -/
theorem hasDerivAt_f (N χ φ : ℝ) (hN : 0 < N) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    HasDerivAt (fun φ => f N χ φ) (f1 N χ φ) φ := by
  have hlog1 : HasDerivAt Real.log ((1 - φ)⁻¹) (1 - φ) :=
    Real.hasDerivAt_log (by linarith)
  have hinner : HasDerivAt (fun φ : ℝ => 1 - φ) (-1) φ := by
    simpa using (hasDerivAt_id φ).const_sub 1
  have hlogcomp :
      HasDerivAt (fun φ : ℝ => Real.log (1 - φ)) (((1 - φ)⁻¹) * (-1)) φ :=
    hlog1.comp φ hinner
  have hA :
      HasDerivAt (fun φ : ℝ => (1 - φ) * Real.log (1 - φ))
        ((-1) * Real.log (1 - φ) + (1 - φ) * (((1 - φ)⁻¹) * (-1))) φ :=
    hinner.mul hlogcomp
  have hB :
      HasDerivAt (fun φ : ℝ => (φ / N) * Real.log φ)
        ((1 / N) * Real.log φ + (φ / N) * (φ⁻¹)) φ := by
    have hdiv : HasDerivAt (fun φ : ℝ => φ / N) (1 / N) φ := by
      simpa using (hasDerivAt_id φ).div_const N
    have hlog : HasDerivAt Real.log (φ⁻¹) φ := Real.hasDerivAt_log (ne_of_gt hφ0)
    exact hdiv.mul hlog
  have hC :
      HasDerivAt (fun φ : ℝ => χ * φ * (1 - φ)) (χ * (1 - 2 * φ)) φ := by
    have h1 : HasDerivAt (fun φ : ℝ => χ * φ) χ φ := by
      simpa using (hasDerivAt_id φ).const_mul χ
    have h2 : HasDerivAt (fun φ : ℝ => 1 - φ) (-1) φ := by
      simpa using (hasDerivAt_id φ).const_sub 1
    have hm := h1.mul h2
    convert hm using 1
    ring
  have hsum := (hA.add hB).add hC
  have hderiv :
      (-1) * Real.log (1 - φ) + (1 - φ) * (((1 - φ)⁻¹) * (-1)) +
          ((1 / N) * Real.log φ + (φ / N) * (φ⁻¹)) + χ * (1 - 2 * φ) =
        f1 N χ φ := by
    dsimp [f1]
    field_simp [ne_of_gt hN, ne_of_gt hφ0,
      (by linarith : (1 : ℝ) - φ ≠ 0)]
    ring
  rw [hderiv] at hsum
  simpa [f] using hsum

/-- The second derivative certificate, local at every admissible composition. -/
theorem hasDerivAt_f1 (N χ φ : ℝ) (hN : 0 < N) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    HasDerivAt (fun φ => f1 N χ φ) (f2 N χ φ) φ := by
  have hlogcomp :
      HasDerivAt (fun φ : ℝ => Real.log (1 - φ)) (((1 - φ)⁻¹) * (-1)) φ := by
    have hlog1 : HasDerivAt Real.log ((1 - φ)⁻¹) (1 - φ) :=
      Real.hasDerivAt_log (by linarith)
    have hinner : HasDerivAt (fun φ : ℝ => 1 - φ) (-1) φ := by
      simpa using (hasDerivAt_id φ).const_sub 1
    exact hlog1.comp φ hinner
  have hA :
      HasDerivAt (fun φ : ℝ => -Real.log (1 - φ))
        (-(((1 - φ)⁻¹) * (-1))) φ :=
    hlogcomp.neg
  have hA' :
      HasDerivAt (fun φ : ℝ => -Real.log (1 - φ) - 1)
        (-(((1 - φ)⁻¹) * (-1)) - 0) φ :=
    hA.sub (hasDerivAt_const φ 1)
  have hlogφ : HasDerivAt Real.log (φ⁻¹) φ :=
    Real.hasDerivAt_log (ne_of_gt hφ0)
  have hB1 : HasDerivAt (fun φ : ℝ => Real.log φ + 1) (φ⁻¹) φ :=
    hlogφ.add_const 1
  have hB :
      HasDerivAt (fun φ : ℝ => (Real.log φ + 1) / N) (φ⁻¹ / N) φ :=
    hB1.div_const N
  have h1 : HasDerivAt (fun φ : ℝ => 1 - 2 * φ) (-2) φ := by
    have htwo : HasDerivAt (fun φ : ℝ => 2 * φ) 2 φ := by
      simpa using (hasDerivAt_id φ).const_mul 2
    have := htwo.const_sub 1
    simpa using this
  have hC :
      HasDerivAt (fun φ : ℝ => χ * (1 - 2 * φ)) (χ * (-2)) φ :=
    h1.const_mul χ
  have hsum := (hA'.add hB).add hC
  have hderiv :
      (-(((1 - φ)⁻¹) * (-1)) - 0) + (φ⁻¹ / N) + χ * (-2) =
        f2 N χ φ := by
    dsimp [f2]
    field_simp [ne_of_gt hN, ne_of_gt hφ0,
      (by linarith : (1 : ℝ) - φ ≠ 0)]
    ring
  rw [hderiv] at hsum
  simpa [f1] using hsum

/-- The third derivative certificate, local at every admissible composition. -/
theorem hasDerivAt_f2 (N χ φ : ℝ) (hN : 0 < N) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    HasDerivAt (fun φ => f2 N χ φ) (f3 N φ) φ := by
  have hne1 : (1 : ℝ) - φ ≠ 0 := by linarith
  have hbase : HasDerivAt (fun φ : ℝ => 1 - φ) (-1) φ := by
    simpa using (hasDerivAt_id φ).const_sub 1
  have hA : HasDerivAt (fun φ : ℝ => (1 - φ)⁻¹) (-(-1) / (1 - φ) ^ 2) φ :=
    hbase.inv hne1
  have hden : HasDerivAt (fun φ : ℝ => N * φ) N φ := by
    simpa using (hasDerivAt_id φ).const_mul N
  have hB : HasDerivAt (fun φ : ℝ => (N * φ)⁻¹) (-N / (N * φ) ^ 2) φ :=
    hden.inv (by positivity)
  have hC : HasDerivAt (fun φ : ℝ => 2 * χ) 0 φ :=
    hasDerivAt_const φ (2 * χ)
  have hsum := (hA.add hB).sub hC
  have hderiv :
      (-(-1) / (1 - φ) ^ 2) + (-N / (N * φ) ^ 2) - 0 = f3 N φ := by
    dsimp [f3]
    field_simp [ne_of_gt hN, ne_of_gt hφ0, hne1]
    ring
  rw [hderiv] at hsum
  simpa [f2, one_div] using hsum

/-- The first derivative certificate stated directly on the admissible domain. -/
theorem hasDerivAt_f_of_admissible (N χ φ : ℝ) (h : Admissible N φ) :
    HasDerivAt (fun φ => f N χ φ) (f1 N χ φ) φ :=
  hasDerivAt_f N χ φ h.1 h.2.1 h.2.2

/-- The second derivative certificate stated directly on the admissible domain. -/
theorem hasDerivAt_f1_of_admissible (N χ φ : ℝ) (h : Admissible N φ) :
    HasDerivAt (fun φ => f1 N χ φ) (f2 N χ φ) φ :=
  hasDerivAt_f1 N χ φ h.1 h.2.1 h.2.2

/-- The third derivative certificate stated directly on the admissible domain. -/
theorem hasDerivAt_f2_of_admissible (N χ φ : ℝ) (h : Admissible N φ) :
    HasDerivAt (fun φ => f2 N χ φ) (f3 N φ) φ :=
  hasDerivAt_f2 N χ φ h.1 h.2.1 h.2.2

/-- The three derivative certificates bundled together at one admissible point.
This is a convenience conjunction, not a stronger analytic statement. -/
theorem hasDerivAt_chain (N χ φ : ℝ) (hN : 0 < N) (hφ0 : 0 < φ) (hφ1 : φ < 1) :
    HasDerivAt (fun φ => f N χ φ) (f1 N χ φ) φ ∧
      HasDerivAt (fun φ => f1 N χ φ) (f2 N χ φ) φ ∧
        HasDerivAt (fun φ => f2 N χ φ) (f3 N φ) φ :=
  ⟨hasDerivAt_f N χ φ hN hφ0 hφ1,
    hasDerivAt_f1 N χ φ hN hφ0 hφ1,
    hasDerivAt_f2 N χ φ hN hφ0 hφ1⟩

end Polymer

end ChemGenealogy
