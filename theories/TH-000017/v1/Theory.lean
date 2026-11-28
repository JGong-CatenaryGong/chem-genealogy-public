/-
ChemGenealogy.Domains.Polymer.CriticalAlgebra

The algebraic critical-point layer of the finite-`N` Flory–Huggins model.

The critical composition and interaction parameter are
  phiCritical(N) = 1 / (1 + sqrt N),
  chiCritical(N) = (1 / 2) * (1 + 1 / sqrt N)^2.

The main theorem proves that, on the open physical domain `N > 0` and
`0 < phi < 1`, the two residual equations `f2 = 0` and `f3 = 0` are equivalent
to the joint assignment `(phi, chi) = (phiCritical N, chiCritical N)`.

This is a statement about the declared mean-field residual equations. It does
not identify cloud points with spinodal points, does not assert the theta
condition, and does not state an asymptotic limit.
-/
import ChemGenealogy.Domains.Polymer.FloryHuggins

namespace ChemGenealogy

namespace Polymer

/-- The critical composition of the finite-`N` model. -/
noncomputable def criticalPhi (N : ℝ) : ℝ :=
  1 / (1 + Real.sqrt N)

/-- The critical interaction parameter of the finite-`N` model. -/
noncomputable def criticalChi (N : ℝ) : ℝ :=
  (1 / 2) * (1 + 1 / Real.sqrt N) ^ 2

/-- The critical composition is strictly positive for positive `N`. -/
theorem criticalPhi_pos (N : ℝ) (hN : 0 < N) : 0 < criticalPhi N := by
  have hden : 0 < 1 + Real.sqrt N := by positivity
  exact one_div_pos.mpr hden

/-- The critical composition is strictly below one for positive `N`. -/
theorem criticalPhi_lt_one (N : ℝ) (hN : 0 < N) : criticalPhi N < 1 := by
  have hden : 0 < 1 + Real.sqrt N := by positivity
  rw [criticalPhi, div_lt_one hden]
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  linarith

/-- The critical composition lies strictly between zero and one. -/
theorem criticalPhi_between (N : ℝ) (hN : 0 < N) :
    0 < criticalPhi N ∧ criticalPhi N < 1 :=
  ⟨criticalPhi_pos N hN, criticalPhi_lt_one N hN⟩

/-- The critical interaction parameter is strictly above one half for every
finite positive `N`. -/
theorem criticalChi_gt_half (N : ℝ) (hN : 0 < N) : 1 / 2 < criticalChi N := by
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hinv : 0 < 1 / Real.sqrt N := one_div_pos.mpr hsqrt
  have hgt : 1 < 1 + 1 / Real.sqrt N := by linarith
  have hsq : 1 < (1 + 1 / Real.sqrt N) ^ 2 :=
    one_lt_pow₀ hgt (by norm_num)
  dsimp [criticalChi]
  nlinarith

/-- At `N = 1` the critical composition is one half. -/
theorem criticalPhi_one : criticalPhi 1 = 1 / 2 := by
  dsimp [criticalPhi]
  norm_num [Real.sqrt_one]

/-- At `N = 1` the critical interaction parameter is two. -/
theorem criticalChi_one : criticalChi 1 = 2 := by
  dsimp [criticalChi]
  norm_num [Real.sqrt_one]

/-! ## Residual equations -/

/-- `f3 = 0` is exactly the squared balance `(1 - phi)^2 = N * phi^2`. This is
the algebraic form used to avoid taking a square root of an unconstrained sign. -/
theorem f3_eq_zero_iff_sq (N φ : ℝ) (hN : 0 < N) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) :
    f3 N φ = 0 ↔ (1 - φ) ^ 2 = N * φ ^ 2 := by
  have hpos1 : (1 : ℝ) - φ ≠ 0 := by linarith
  have hpos2 : N * φ ^ 2 ≠ 0 :=
    mul_ne_zero (ne_of_gt hN) (pow_ne_zero 2 (ne_of_gt hφ0))
  constructor
  · intro h
    have h' : 1 / (1 - φ) ^ 2 = 1 / (N * φ ^ 2) := by
      dsimp [f3] at h
      linarith
    have hden1 : (1 - φ) ^ 2 ≠ 0 := pow_ne_zero 2 hpos1
    have := (div_eq_div_iff hden1 hpos2).mp h'
    simpa using this.symm
  · intro h
    have hden1 : (1 - φ) ^ 2 ≠ 0 := pow_ne_zero 2 hpos1
    have hdiv : 1 / (1 - φ) ^ 2 = 1 / (N * φ ^ 2) := by
      rw [div_eq_div_iff hden1 hpos2]
      simpa using h.symm
    dsimp [f3]
    linarith

/-- On the open physical domain, `f3 = 0` is equivalent to the critical
composition. -/
theorem f3_eq_zero_iff_phi (N φ : ℝ) (hN : 0 < N) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) :
    f3 N φ = 0 ↔ φ = criticalPhi N := by
  set r : ℝ := Real.sqrt N with hr
  have hrpos : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.2 hN
  have hr2 : r ^ 2 = N := by
    rw [hr]
    exact Real.sq_sqrt (le_of_lt hN)
  have hden : 1 + r ≠ 0 := by positivity
  constructor
  · intro h
    have hsq : (1 - φ) ^ 2 = N * φ ^ 2 :=
      (f3_eq_zero_iff_sq N φ hN hφ0 hφ1).mp h
    have hsqr : (1 - φ) ^ 2 = (r * φ) ^ 2 := by
      rw [mul_pow, hr2]
      exact hsq
    have hpos1 : 0 < 1 - φ := by linarith
    have hpos2 : 0 < r * φ := mul_pos hrpos hφ0
    have hlin : 1 - φ = r * φ := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsqr with h | h
      · exact h
      · exfalso
        nlinarith [hpos1, hpos2, h]
    have hphi_mul : φ * (1 + r) = 1 := by nlinarith
    rw [criticalPhi, ← hr]
    field_simp [hden]
    exact hphi_mul
  · intro h
    apply (f3_eq_zero_iff_sq N φ hN hφ0 hφ1).mpr
    have hφr : φ = 1 / (1 + r) := by
      rw [h, criticalPhi, ← hr]
    rw [hφr]
    field_simp [hden]
    rw [hr2]

/-- At the critical composition, the second residual equation determines `chi`
uniquely as the critical interaction parameter. -/
theorem f2_eq_zero_iff_criticalChi (N χ : ℝ) (hN : 0 < N) :
    f2 N χ (criticalPhi N) = 0 ↔ χ = criticalChi N := by
  set r : ℝ := Real.sqrt N with hr
  have hrpos : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.2 hN
  have hr2 : r ^ 2 = N := by
    rw [hr]
    exact Real.sq_sqrt (le_of_lt hN)
  have hden : 1 + r ≠ 0 := by positivity
  have hphi : criticalPhi N = 1 / (1 + r) := by
    rw [criticalPhi, ← hr]
  have hchi : criticalChi N = (1 / 2) * (1 + 1 / r) ^ 2 := by
    rw [criticalChi, ← hr]
  rw [hphi, hchi]
  constructor
  · intro h
    have h' :
        1 / (1 - 1 / (1 + r)) + 1 / (N * (1 / (1 + r))) - 2 * χ = 0 := by
      simpa [f2] using h
    rw [← hr2] at h'
    have h2 :
        2 * χ = 1 / (1 - 1 / (1 + r)) + 1 / (r ^ 2 * (1 / (1 + r))) := by
      linarith
    have hval :
        1 / (1 - 1 / (1 + r)) + 1 / (r ^ 2 * (1 / (1 + r))) =
          (1 + 1 / r) ^ 2 := by
      field_simp [hrpos.ne', hden, pow_ne_zero 2 hrpos.ne']
      ring
    linarith
  · intro h
    dsimp [f2]
    rw [h, ← hr2]
    field_simp [hrpos.ne', hden, pow_ne_zero 2 hrpos.ne']
    ring

/-- The critical composition satisfies the third residual equation. -/
theorem f3_criticalPhi (N : ℝ) (hN : 0 < N) : f3 N (criticalPhi N) = 0 := by
  set r : ℝ := Real.sqrt N with hr
  have hrpos : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.2 hN
  have hr2 : r ^ 2 = N := by
    rw [hr]
    exact Real.sq_sqrt (le_of_lt hN)
  have hden : 1 + r ≠ 0 := by positivity
  have hphi : criticalPhi N = 1 / (1 + r) := by
    rw [criticalPhi, ← hr]
  rw [hphi, ← hr2]
  dsimp [f3]
  field_simp [hrpos.ne', hden, pow_ne_zero 2 hrpos.ne']

/-- The critical pair satisfies both residual equations. -/
theorem critical_pair_residuals (N : ℝ) (hN : 0 < N) :
    f2 N (criticalChi N) (criticalPhi N) = 0 ∧
      f3 N (criticalPhi N) = 0 :=
  ⟨(f2_eq_zero_iff_criticalChi N (criticalChi N) hN).mpr rfl,
    f3_criticalPhi N hN⟩

/-- The joint critical residual characterization: on the open physical domain,
the two residual equations hold jointly exactly at the critical composition and
critical interaction parameter. -/
theorem critical_iff_residuals (N χ φ : ℝ) (hN : 0 < N) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) :
    (f2 N χ φ = 0 ∧ f3 N φ = 0) ↔
      φ = criticalPhi N ∧ χ = criticalChi N := by
  constructor
  · rintro ⟨hf2, hf3⟩
    have hphi : φ = criticalPhi N :=
      (f3_eq_zero_iff_phi N φ hN hφ0 hφ1).mp hf3
    have hf2' : f2 N χ (criticalPhi N) = 0 := by
      simpa [hphi] using hf2
    exact ⟨hphi, (f2_eq_zero_iff_criticalChi N χ hN).mp hf2'⟩
  · rintro ⟨hphi, hchi⟩
    constructor
    · rw [hphi, hchi]
      exact (f2_eq_zero_iff_criticalChi N (criticalChi N) hN).mpr rfl
    · rw [hphi]
      exact f3_criticalPhi N hN

/-- Non-vacuity witness: at `N = 1`, `phi = 1/2` and `chi = 2` satisfy both
residual equations. -/
theorem residual_witness :
    f2 1 2 (1 / 2) = 0 ∧ f3 1 (1 / 2) = 0 := by
  constructor <;> norm_num [f2, f3]

/-- The witness is exactly the critical pair at `N = 1`. -/
theorem residual_witness_is_critical :
    criticalPhi 1 = 1 / 2 ∧ criticalChi 1 = 2 :=
  ⟨criticalPhi_one, criticalChi_one⟩

/-- Pointwise form of the refuted universal claim. The universal proposition
`forall positive N, chiCritical N = 1/2` fails at `N = 1`. -/
theorem not_universal_criticalChi_eq_half :
    ¬ (∀ N : ℝ, 0 < N → criticalChi N = 1 / 2) := by
  intro h
  have h1 : criticalChi 1 = 1 / 2 := h 1 (by norm_num)
  rw [criticalChi_one] at h1
  norm_num at h1

end Polymer

end ChemGenealogy
