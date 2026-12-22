/-
  Interface copy of accepted left formalization.
  theory_no: TH-000221
  version: 1
  submission_id: sub_ceb6791d793ca6372ce7c590
  repo_path: theories/TH-000221/v1/submissions/sub_ceb6791d793ca6372ce7c590
  repo_commit: 2dc06ab01d5c826b5a2c94a16557206ff5b40759

  Declaration names, signatures and proof terms are kept verbatim from the
  accepted `Definitions.lean`, `Statements.lean` and `Proofs/Witness.lean`.
  Module-local imports (`Definitions`, `Statements`, `Proofs.Witness`) are
  hoisted/removed so that the file is self-contained as `Proofs.LeftInterface`,
  and section/namespace scopes left open by the original module boundaries are
  closed with `end` at the original file boundaries.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- ===== Verbatim source body from `left_Definitions.lean` (module-local imports removed) ===== -/
/-
  Definitions for TH-000221: Exact Factorization of the Electron–Nuclear
  Wavefunction.

  At a fixed nuclear configuration and time, the electronic degrees of freedom
  are represented by a vector in a complex normed space `E`.  For the physical
  case `E` is the electronic `L²` space; the only structure used below is the
  norm, whose square models the electronic marginal density
  `∫ |Ψ(x,Q,t)|² dx`.  Nuclear configurations and time are collected in an
  arbitrary index type `ι`.
-/


namespace EXF

noncomputable section

/-- The reduced Planck constant derived from the kernel Planck constant by the
standard convention `ħ = h / (2π)`. -/
def hbar (C : ChemLean.Kernel.PhysicalConstants) : ℝ :=
  C.h / (2 * Real.pi)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Electronic marginal density at a fixed nuclear configuration and time,
identified with the squared electronic norm `‖Ψ‖² = ∫ |Ψ(x)|² dx`. -/
def marginalDensity (Ψ : E) : ℝ :=
  ‖Ψ‖ ^ 2

/-- The unit complex phase `e^{i S / ħ}` of a real phase `S`. -/
def phaseFactor (hb : ℝ) (S : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((S / hb : ℝ) : ℂ))

/-- The nuclear marginal amplitude
`χ(Q,t) = e^{i S(Q,t)/ħ} [∫ |Ψ(x,Q,t)|² dx]^{1/2}`. -/
def nuclearAmplitude (hb : ℝ) (S : ℝ) (Ψ : E) : ℂ :=
  phaseFactor hb S * ((Real.sqrt (marginalDensity Ψ) : ℝ) : ℂ)

/-- The conditional electronic amplitude `Φ(x,t,Q) = Ψ(x,Q,t) / χ(Q,t)`. -/
def conditionalAmplitude (χ : ℂ) (Ψ : E) : E :=
  χ⁻¹ • Ψ

/-- The gauge action on the nuclear marginal amplitude,
`χ ↦ e^{-i θ/ħ} χ`, written for an arbitrary unit complex number `u`. -/
def gaugeAmplitude (u χ : ℂ) : ℂ :=
  u⁻¹ * χ

/-- The gauge action on the conditional electronic amplitude,
`Φ ↦ e^{i θ/ħ} Φ`, written for an arbitrary unit complex number `u`. -/
def gaugeConditional (u : ℂ) (Φ : E) : E :=
  u • Φ

variable {ι : Type*}

/-- The nuclear amplitude of an indexed family of electronic states. -/
def chi (hb : ℝ) (S : ι → ℝ) (Ψ : ι → E) (i : ι) : ℂ :=
  nuclearAmplitude hb (S i) (Ψ i)

/-- The conditional electronic amplitude of an indexed family of electronic
states.  It is normalized at every index where the electronic state is
nonzero. -/
def phi (hb : ℝ) (S : ι → ℝ) (Ψ : ι → E) (i : ι) : E :=
  conditionalAmplitude (chi hb S Ψ i) (Ψ i)

end

end EXF

/- ===== Verbatim source body from `left_Statements.lean` (module-local imports removed) ===== -/
/-
  Statements and proofs for TH-000221: Exact Factorization of the
  Electron–Nuclear Wavefunction.

  The file proves, at the level of a complex normed electronic space indexed by
  nuclear configurations and time:

  * the exact product reconstruction `Ψ = χ Φ`;
  * partial normalization `‖Φ‖ = 1` at every non-nodal configuration;
  * the marginal identity `‖χ‖² = ∫ |Ψ|²`;
  * gauge invariance under `χ ↦ e^{-i θ/ħ} χ` and `Φ ↦ e^{i θ/ħ} Φ`;
  * uniqueness of the pair up to gauge;
  * exclusion of nodal configurations at which the marginal vanishes.

  No claim is made about choosing a phase, solving the coupled marginal and
  conditional equations, or approximating the electronic state by a single
  Born–Oppenheimer product.
-/



set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace EXF

open Complex

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## The reduced Planck constant -/

theorem hbar_pos (C : ChemLean.Kernel.PhysicalConstants) : 0 < hbar C := by
  unfold hbar
  exact div_pos C.h_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)

theorem hbar_ne_zero (C : ChemLean.Kernel.PhysicalConstants) : hbar C ≠ 0 :=
  ne_of_gt (hbar_pos C)

/-! ## The electronic marginal density -/

theorem marginalDensity_nonneg (Ψ : E) : 0 ≤ marginalDensity Ψ := by
  unfold marginalDensity
  exact sq_nonneg _

theorem marginalDensity_eq_zero_iff (Ψ : E) : marginalDensity Ψ = 0 ↔ Ψ = 0 := by
  unfold marginalDensity
  rw [sq_eq_zero_iff, norm_eq_zero]

theorem marginalDensity_pos_of_ne_zero (Ψ : E) (hΨ : Ψ ≠ 0) :
    0 < marginalDensity Ψ := by
  unfold marginalDensity
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hΨ)

theorem sqrt_marginalDensity (Ψ : E) :
    Real.sqrt (marginalDensity Ψ) = ‖Ψ‖ := by
  unfold marginalDensity
  exact Real.sqrt_sq (norm_nonneg Ψ)

/-! ## The phase factor and the nuclear amplitude -/

theorem phaseFactor_norm (hb S : ℝ) : ‖phaseFactor hb S‖ = 1 := by
  unfold phaseFactor
  rw [mul_comm Complex.I ((S / hb : ℝ) : ℂ)]
  exact Complex.norm_exp_ofReal_mul_I (S / hb)

theorem phaseFactor_ne_zero (hb S : ℝ) : phaseFactor hb S ≠ 0 := by
  intro h
  have h1 : (0 : ℝ) = 1 := by
    simpa [h] using phaseFactor_norm hb S
  exact zero_ne_one h1

theorem phaseFactor_neg (hb θ : ℝ) :
    phaseFactor hb (-θ) = (phaseFactor hb θ)⁻¹ := by
  unfold phaseFactor
  rw [neg_div, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

theorem phaseFactor_pi_mul (hb : ℝ) (hhb : hb ≠ 0) :
    phaseFactor hb (Real.pi * hb) = -1 := by
  unfold phaseFactor
  have hdiv : (Real.pi * hb) / hb = Real.pi := by
    field_simp [hhb]
  rw [hdiv, mul_comm Complex.I (Real.pi : ℂ)]
  exact Complex.exp_pi_mul_I

theorem phaseFactor_neg_pi_mul (hb : ℝ) (hhb : hb ≠ 0) :
    phaseFactor hb (-(Real.pi * hb)) = -1 := by
  rw [phaseFactor_neg, phaseFactor_pi_mul hb hhb]
  simp

theorem nuclearAmplitude_norm (hb S : ℝ) (Ψ : E) :
    ‖nuclearAmplitude hb S Ψ‖ = Real.sqrt (marginalDensity Ψ) := by
  unfold nuclearAmplitude
  rw [norm_mul, phaseFactor_norm, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem nuclearAmplitude_norm_eq_norm (hb S : ℝ) (Ψ : E) :
    ‖nuclearAmplitude hb S Ψ‖ = ‖Ψ‖ := by
  rw [nuclearAmplitude_norm, sqrt_marginalDensity]

theorem nuclearAmplitude_ne_zero (hb S : ℝ) (Ψ : E) (hΨ : Ψ ≠ 0) :
    nuclearAmplitude hb S Ψ ≠ 0 := by
  intro h
  have hnorm := nuclearAmplitude_norm_eq_norm hb S Ψ
  rw [h, norm_zero] at hnorm
  exact hΨ (norm_eq_zero.mp hnorm.symm)

theorem nuclearAmplitude_marginal (hb S : ℝ) (Ψ : E) :
    ‖nuclearAmplitude hb S Ψ‖ ^ 2 = marginalDensity Ψ := by
  rw [nuclearAmplitude_norm, Real.sq_sqrt (marginalDensity_nonneg Ψ)]

/-! ## The conditional amplitude -/

theorem nuclearAmplitude_mul_conditionalAmplitude (hb S : ℝ) (Ψ : E)
    (hΨ : Ψ ≠ 0) :
    nuclearAmplitude hb S Ψ •
        conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ = Ψ := by
  unfold conditionalAmplitude
  rw [smul_smul, mul_inv_cancel₀ (nuclearAmplitude_ne_zero hb S Ψ hΨ), one_smul]

theorem conditionalAmplitude_norm (hb S : ℝ) (Ψ : E) (hΨ : Ψ ≠ 0) :
    ‖conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ‖ = 1 := by
  unfold conditionalAmplitude
  rw [norm_smul, norm_inv, nuclearAmplitude_norm_eq_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΨ)

/-! ## Exact factorization at one nuclear configuration and time -/

theorem exact_factorization_at (hb : ℝ) (hhb : hb ≠ 0) (Ψ : E) (hΨ : Ψ ≠ 0)
    (S : ℝ) :
    let χ := nuclearAmplitude hb S Ψ
    let Φ := conditionalAmplitude χ Ψ
    Ψ = χ • Φ ∧ ‖Φ‖ = 1 ∧ ‖χ‖ ^ 2 = marginalDensity Ψ := by
  dsimp only
  exact ⟨(nuclearAmplitude_mul_conditionalAmplitude hb S Ψ hΨ).symm,
    conditionalAmplitude_norm hb S Ψ hΨ,
    nuclearAmplitude_marginal hb S Ψ⟩

/-! ## Characterization of non-nodal configurations -/

theorem exists_normalized_factorization_iff (hb : ℝ) (hhb : hb ≠ 0) (Ψ : E) :
    (∃ χ : ℂ, ∃ Φ : E, χ ≠ 0 ∧ Ψ = χ • Φ ∧ ‖Φ‖ = 1) ↔
      marginalDensity Ψ ≠ 0 := by
  constructor
  · rintro ⟨χ, Φ, hχ, hprod, hnorm⟩
    intro hm
    have h0 : Ψ = 0 := (marginalDensity_eq_zero_iff Ψ).mp hm
    have hzero : χ • Φ = 0 := by
      rw [← hprod, h0]
    have hnormχ : ‖χ‖ = 0 := by
      have h := congrArg norm hzero
      simpa [norm_smul, hnorm] using h
    exact hχ (norm_eq_zero.mp hnormχ)
  · intro hne
    have hΨ : Ψ ≠ 0 := by
      intro h0
      exact hne ((marginalDensity_eq_zero_iff Ψ).mpr h0)
    refine ⟨nuclearAmplitude hb 0 Ψ,
      conditionalAmplitude (nuclearAmplitude hb 0 Ψ) Ψ,
      nuclearAmplitude_ne_zero hb 0 Ψ hΨ, ?_, ?_⟩
    · exact (exact_factorization_at hb hhb Ψ hΨ 0).1
    · exact (exact_factorization_at hb hhb Ψ hΨ 0).2.1

/-! ## Gauge invariance -/

theorem gauge_invariance_at (hb : ℝ) (hhb : hb ≠ 0) (Ψ : E) (hΨ : Ψ ≠ 0)
    (S : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    let χ := nuclearAmplitude hb S Ψ
    let Φ := conditionalAmplitude χ Ψ
    Ψ = gaugeAmplitude u χ • gaugeConditional u Φ ∧
      ‖gaugeConditional u Φ‖ = 1 ∧
      ‖gaugeAmplitude u χ‖ ^ 2 = marginalDensity Ψ := by
  dsimp only
  have hu0 : u ≠ 0 := by
    intro hu'
    have h0 : ‖u‖ = 0 := by simp [hu']
    rw [hu] at h0
    exact one_ne_zero h0
  refine ⟨?_, ?_, ?_⟩
  · rw [gaugeAmplitude, gaugeConditional, smul_smul]
    have hscalar : (u⁻¹ * nuclearAmplitude hb S Ψ) * u =
        nuclearAmplitude hb S Ψ := by
      calc
        (u⁻¹ * nuclearAmplitude hb S Ψ) * u =
            nuclearAmplitude hb S Ψ * (u⁻¹ * u) := by ring
        _ = nuclearAmplitude hb S Ψ := by
          rw [inv_mul_cancel₀ hu0, mul_one]
    rw [hscalar]
    exact (nuclearAmplitude_mul_conditionalAmplitude hb S Ψ hΨ).symm
  · rw [gaugeConditional, norm_smul, hu, one_mul]
    exact conditionalAmplitude_norm hb S Ψ hΨ
  · rw [gaugeAmplitude, norm_mul, norm_inv, hu, inv_one, one_mul]
    exact nuclearAmplitude_marginal hb S Ψ

theorem gauge_invariance_phase_at (hb : ℝ) (hhb : hb ≠ 0) (Ψ : E)
    (hΨ : Ψ ≠ 0) (S θ : ℝ) :
    let χ := nuclearAmplitude hb S Ψ
    let Φ := conditionalAmplitude χ Ψ
    Ψ = (phaseFactor hb (-θ) * χ) • (phaseFactor hb θ • Φ) ∧
      ‖phaseFactor hb θ • Φ‖ = 1 ∧
      ‖phaseFactor hb (-θ) * χ‖ ^ 2 = marginalDensity Ψ := by
  have h := gauge_invariance_at hb hhb Ψ hΨ S (phaseFactor hb θ) (phaseFactor_norm hb θ)
  simpa [gaugeAmplitude, gaugeConditional, phaseFactor_neg] using h

/-! ## Nodal configurations -/

theorem nodal_obstruction (χ : ℂ) :
    conditionalAmplitude χ (0 : E) = 0 ∧
      ‖conditionalAmplitude χ (0 : E)‖ = 0 := by
  unfold conditionalAmplitude
  simp

theorem nodal_no_normalized_conditional (χ : ℂ) (hχ : χ ≠ 0) :
    ‖conditionalAmplitude χ (0 : E)‖ ≠ 1 := by
  have h := (nodal_obstruction (E := E) χ).2
  rw [h]
  norm_num

/-! ## Uniqueness up to gauge -/

theorem unit_eq_phaseFactor (hb : ℝ) (hhb : hb ≠ 0) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ θ : ℝ, u = phaseFactor hb θ := by
  refine ⟨hb * Complex.arg u, ?_⟩
  unfold phaseFactor
  have hdiv : (hb * Complex.arg u) / hb = Complex.arg u := by
    field_simp [hhb]
  rw [hdiv]
  have h := Complex.norm_mul_exp_arg_mul_I u
  have h' : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
    simpa [hu] using h
  rw [mul_comm Complex.I (Complex.arg u : ℂ)]
  exact h'.symm

theorem factorization_unique_up_to_gauge {Ψ : E} {χ₁ χ₂ : ℂ} {Φ₁ Φ₂ : E}
    (h₁ : Ψ = χ₁ • Φ₁) (h₂ : Ψ = χ₂ • Φ₂)
    (hn₁ : ‖Φ₁‖ = 1) (hn₂ : ‖Φ₂‖ = 1) (hΨ : Ψ ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ χ₂ = u * χ₁ ∧ Φ₂ = u⁻¹ • Φ₁ := by
  have hχ₁ : χ₁ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h₁
    exact hΨ h₁
  have hχ₂ : χ₂ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at h₂
    exact hΨ h₂
  have hΦ₁ : Φ₁ = χ₁⁻¹ • Ψ := by
    rw [h₁, smul_smul, inv_mul_cancel₀ hχ₁, one_smul]
  have hΦ₂ : Φ₂ = χ₂⁻¹ • Ψ := by
    rw [h₂, smul_smul, inv_mul_cancel₀ hχ₂, one_smul]
  have hrel : Φ₂ = (χ₂⁻¹ * χ₁) • Φ₁ := by
    rw [hΦ₂, h₁, smul_smul]
  have hnorm : ‖χ₂⁻¹ * χ₁‖ = 1 := by
    have h := congrArg norm hrel
    rw [norm_smul, hn₁, mul_one, hn₂] at h
    exact h.symm
  refine ⟨χ₂ * χ₁⁻¹, ?_, ?_, ?_⟩
  · have hu : χ₂ * χ₁⁻¹ = (χ₂⁻¹ * χ₁)⁻¹ := by
      rw [mul_inv_rev, inv_inv, mul_comm]
    rw [hu, norm_inv, hnorm, inv_one]
  · rw [mul_assoc, inv_mul_cancel₀ hχ₁, mul_one]
  · have hu : (χ₂ * χ₁⁻¹)⁻¹ = χ₂⁻¹ * χ₁ := by
      rw [mul_inv_rev, inv_inv, mul_comm]
    rw [hrel, hu]

theorem factorization_unique_up_to_phase (hb : ℝ) (hhb : hb ≠ 0)
    {Ψ : E} {χ₁ χ₂ : ℂ} {Φ₁ Φ₂ : E}
    (h₁ : Ψ = χ₁ • Φ₁) (h₂ : Ψ = χ₂ • Φ₂)
    (hn₁ : ‖Φ₁‖ = 1) (hn₂ : ‖Φ₂‖ = 1) (hΨ : Ψ ≠ 0) :
    ∃ θ : ℝ, χ₂ = phaseFactor hb θ * χ₁ ∧
      Φ₂ = phaseFactor hb (-θ) • Φ₁ := by
  obtain ⟨u, hu, hχ, hΦ⟩ := factorization_unique_up_to_gauge h₁ h₂ hn₁ hn₂ hΨ
  obtain ⟨θ, hθ⟩ := unit_eq_phaseFactor hb hhb u hu
  refine ⟨θ, ?_, ?_⟩
  · rw [hχ, hθ]
  · rw [hΦ, hθ, ← phaseFactor_neg hb θ]

/-! ## Families over nuclear configurations and time -/

theorem exact_factorization {ι : Type*} (hb : ℝ) (hhb : hb ≠ 0)
    (Ψ : ι → E) (hΨ : ∀ i, Ψ i ≠ 0) (S : ι → ℝ) :
    (∀ i, Ψ i = chi hb S Ψ i • phi hb S Ψ i) ∧
    (∀ i, ‖phi hb S Ψ i‖ = 1) ∧
    (∀ i, ‖chi hb S Ψ i‖ ^ 2 = marginalDensity (Ψ i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (exact_factorization_at hb hhb (Ψ i) (hΨ i) (S i)).1
  · intro i
    exact (exact_factorization_at hb hhb (Ψ i) (hΨ i) (S i)).2.1
  · intro i
    exact (exact_factorization_at hb hhb (Ψ i) (hΨ i) (S i)).2.2

theorem exact_factorization_physical {ι : Type*}
    (C : ChemLean.Kernel.PhysicalConstants) (Ψ : ι → E)
    (hΨ : ∀ i, Ψ i ≠ 0) (S : ι → ℝ) :
    (∀ i, Ψ i = chi (hbar C) S Ψ i • phi (hbar C) S Ψ i) ∧
    (∀ i, ‖phi (hbar C) S Ψ i‖ = 1) ∧
    (∀ i, ‖chi (hbar C) S Ψ i‖ ^ 2 = marginalDensity (Ψ i)) :=
  exact_factorization (hbar C) (hbar_ne_zero C) Ψ hΨ S

theorem gauge_invariance {ι : Type*} (hb : ℝ) (hhb : hb ≠ 0)
    (Ψ : ι → E) (hΨ : ∀ i, Ψ i ≠ 0) (S : ι → ℝ) (θ : ι → ℝ) :
    (∀ i, Ψ i = (phaseFactor hb (-(θ i)) * chi hb S Ψ i) •
        (phaseFactor hb (θ i) • phi hb S Ψ i)) ∧
    (∀ i, ‖phaseFactor hb (θ i) • phi hb S Ψ i‖ = 1) ∧
    (∀ i, ‖phaseFactor hb (-(θ i)) * chi hb S Ψ i‖ ^ 2 =
      marginalDensity (Ψ i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h := gauge_invariance_phase_at hb hhb (Ψ i) (hΨ i) (S i) (θ i)
    simpa [chi, phi] using h.1
  · intro i
    have h := gauge_invariance_phase_at hb hhb (Ψ i) (hΨ i) (S i) (θ i)
    simpa [chi, phi] using h.2.1
  · intro i
    have h := gauge_invariance_phase_at hb hhb (Ψ i) (hΨ i) (S i) (θ i)
    simpa [chi, phi] using h.2.2

theorem factorization_unique_family {ι : Type*} (hb : ℝ) (hhb : hb ≠ 0)
    (Ψ : ι → E) (hΨ : ∀ i, Ψ i ≠ 0) (S : ι → ℝ)
    (χ₂ : ι → ℂ) (Φ₂ : ι → E)
    (hprod : ∀ i, Ψ i = χ₂ i • Φ₂ i)
    (hnorm : ∀ i, ‖Φ₂ i‖ = 1) :
    ∀ i, ∃ θ : ℝ, χ₂ i = phaseFactor hb θ * chi hb S Ψ i ∧
      Φ₂ i = phaseFactor hb (-θ) • phi hb S Ψ i := by
  intro i
  have h := exact_factorization_at hb hhb (Ψ i) (hΨ i) (S i)
  have h₁ : Ψ i = chi hb S Ψ i • phi hb S Ψ i := by
    simpa [chi, phi] using h.1
  have hn₁ : ‖phi hb S Ψ i‖ = 1 := by
    simpa [chi, phi] using h.2.1
  exact factorization_unique_up_to_phase hb hhb h₁ (hprod i) hn₁ (hnorm i) (hΨ i)

/-! ## The phase is not fixed by the product statement -/

theorem phase_ambiguity (hb : ℝ) (hhb : hb ≠ 0) (Ψ : E) (hΨ : Ψ ≠ 0)
    (S : ℝ) :
    phaseFactor hb (-(Real.pi * hb)) * nuclearAmplitude hb S Ψ ≠
        nuclearAmplitude hb S Ψ ∧
      phaseFactor hb (Real.pi * hb) •
          conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ ≠
        conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ ∧
      Ψ = (phaseFactor hb (-(Real.pi * hb)) * nuclearAmplitude hb S Ψ) •
        (phaseFactor hb (Real.pi * hb) •
          conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ) ∧
      ‖phaseFactor hb (Real.pi * hb) •
          conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ‖ = 1 ∧
      ‖phaseFactor hb (-(Real.pi * hb)) * nuclearAmplitude hb S Ψ‖ ^ 2 =
        marginalDensity Ψ := by
  have hneg := phaseFactor_neg_pi_mul hb hhb
  have hpos := phaseFactor_pi_mul hb hhb
  have hχ : nuclearAmplitude hb S Ψ ≠ 0 := nuclearAmplitude_ne_zero hb S Ψ hΨ
  have hΦ : conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ ≠ 0 := by
    intro h0
    have hn := conditionalAmplitude_norm hb S Ψ hΨ
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hg := gauge_invariance_phase_at hb hhb Ψ hΨ S (Real.pi * hb)
  refine ⟨?_, ?_, hg.1, hg.2.1, hg.2.2⟩
  · intro h
    have hχ' : phaseFactor hb (-(Real.pi * hb)) * nuclearAmplitude hb S Ψ =
        -nuclearAmplitude hb S Ψ := by
      rw [hneg]
      ring
    rw [hχ'] at h
    have h2 : (2 : ℂ) * nuclearAmplitude hb S Ψ = 0 := by
      have hzero : nuclearAmplitude hb S Ψ + nuclearAmplitude hb S Ψ = 0 := by
        calc
          nuclearAmplitude hb S Ψ + nuclearAmplitude hb S Ψ =
              -nuclearAmplitude hb S Ψ + nuclearAmplitude hb S Ψ := by rw [h]
          _ = 0 := by ring
      calc
        (2 : ℂ) * nuclearAmplitude hb S Ψ =
            nuclearAmplitude hb S Ψ + nuclearAmplitude hb S Ψ := by ring
        _ = 0 := hzero
    exact hχ ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  · intro h
    have hΦ' : phaseFactor hb (Real.pi * hb) •
        conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ =
        -conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ := by
      rw [hpos]
      simp
    rw [hΦ'] at h
    have h2 : (2 : ℂ) • conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ = 0 := by
      have hzero : conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ +
          conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ = 0 := by
        calc
          conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ +
              conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ =
              -conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ +
                conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ := by rw [h]
          _ = 0 := by simp
      calc
        (2 : ℂ) • conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ =
            conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ +
              conditionalAmplitude (nuclearAmplitude hb S Ψ) Ψ := by
          rw [two_smul]
        _ = 0 := hzero
    exact hΦ (smul_eq_zero.mp h2 |>.resolve_left (by norm_num))
end
end EXF

/- ===== Verbatim source body from `left_Proofs_Witness.lean` (module-local imports removed) ===== -/
/-
  Concrete non-vacuity witness for TH-000221.

  Take a one-dimensional electronic space `E = ℂ`, a single nuclear
  configuration/time, a nonzero electronic state `Ψ = 1`, and a concrete
  kernel physical-constant record.  The witness evaluates the exact
  factorization, its partial normalization, the marginal identity, the
  nontrivial phase gauge, and the nodal obstruction at explicit values.
-/


namespace EXF

open Complex

noncomputable section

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

theorem witness_hbar_pos : 0 < hbar witnessConstants := hbar_pos witnessConstants

theorem witness_phase_values :
    phaseFactor (hbar witnessConstants) 0 = 1 ∧
      nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ) = 1 ∧
      conditionalAmplitude
          (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [phaseFactor]
  · simp [nuclearAmplitude, marginalDensity, phaseFactor]
  · simp [conditionalAmplitude, nuclearAmplitude, marginalDensity, phaseFactor]

theorem witness_exact_factorization :
    (1 : ℂ) =
        nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ) •
          conditionalAmplitude
            (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ) ∧
      ‖conditionalAmplitude
          (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ)‖ = 1 ∧
      ‖nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)‖ ^ 2 =
        marginalDensity (1 : ℂ) := by
  have h := exact_factorization_at (E := ℂ) (hb := hbar witnessConstants)
    (hbar_ne_zero witnessConstants) (1 : ℂ) (by norm_num) 0
  simpa [chi, phi] using h

theorem witness_gauge :
    (1 : ℂ) =
        (phaseFactor (hbar witnessConstants) (-(Real.pi * hbar witnessConstants)) *
            nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) •
          (phaseFactor (hbar witnessConstants) (Real.pi * hbar witnessConstants) •
            conditionalAmplitude
              (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ)) ∧
      ‖phaseFactor (hbar witnessConstants) (Real.pi * hbar witnessConstants) •
          conditionalAmplitude
            (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ)‖ = 1 ∧
      ‖phaseFactor (hbar witnessConstants) (-(Real.pi * hbar witnessConstants)) *
          nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)‖ ^ 2 =
        marginalDensity (1 : ℂ) := by
  have h := gauge_invariance_phase_at (E := ℂ) (hb := hbar witnessConstants)
    (hbar_ne_zero witnessConstants) (1 : ℂ) (by norm_num) 0
    (Real.pi * hbar witnessConstants)
  simpa [chi, phi] using h

theorem witness_nodal :
    ‖conditionalAmplitude (1 : ℂ) (0 : ℂ)‖ ≠ 1 := by
  have h := nodal_no_normalized_conditional (E := ℂ) (1 : ℂ) (by norm_num)
  simpa using h

theorem witness_bundle :
    0 < hbar witnessConstants ∧
      (1 : ℂ) =
        nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ) •
          conditionalAmplitude
            (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ) ∧
      ‖conditionalAmplitude
          (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ)‖ = 1 ∧
      ‖nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)‖ ^ 2 =
        marginalDensity (1 : ℂ) ∧
      ‖conditionalAmplitude (1 : ℂ) (0 : ℂ)‖ ≠ 1 := by
  exact ⟨witness_hbar_pos, witness_exact_factorization.1,
    witness_exact_factorization.2.1, witness_exact_factorization.2.2,
    witness_nodal⟩

end

end EXF
