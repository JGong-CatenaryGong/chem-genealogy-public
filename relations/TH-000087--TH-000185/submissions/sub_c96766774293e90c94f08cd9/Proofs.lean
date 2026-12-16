import Statements

set_option linter.unusedVariables false

/-!
# ChemRelation — proofs
-/

namespace ChemRelation

open Filter
open scoped BigOperators Topology

/-! ## Exact decomposition of the Morse ladder -/

theorem energy_decomposition (hbar omega De : ℝ) (v : ℕ) :
    MORSE.epsMorse hbar omega De v
      = harmonicEnergy hbar omega v - (harmonicEnergy hbar omega v) ^ 2 / (4 * De) := by
  unfold MORSE.epsMorse harmonicEnergy
  ring

theorem spacing_factor (hbar omega De : ℝ) (v : ℕ) :
    MORSE.spacing hbar omega De v
      = harmonicSpacing hbar omega *
          (1 - 2 * MORSE.anharmonicity hbar omega De * ((v : ℝ) + 1)) := rfl

theorem spacing_harmonic_iff (hbar omega De : ℝ) (h : hbar * omega ≠ 0) (v : ℕ) :
    MORSE.spacing hbar omega De v = harmonicSpacing hbar omega ↔
      MORSE.anharmonicity hbar omega De = 0 := by
  unfold MORSE.spacing harmonicSpacing
  constructor
  · intro hh
    have hh' : hbar * omega * (1 - 2 * MORSE.anharmonicity hbar omega De * ((v : ℝ) + 1))
        = hbar * omega * 1 := by rw [mul_one]; exact hh
    have h1 := mul_left_cancel₀ h hh'
    have h2 : 2 * MORSE.anharmonicity hbar omega De * ((v : ℝ) + 1) = 0 := by linarith
    have h2' : (2 * ((v : ℝ) + 1)) * MORSE.anharmonicity hbar omega De = 0 := by
      rw [← h2]; ring
    have hv : (2 * ((v : ℝ) + 1)) ≠ 0 := by positivity
    rcases mul_eq_zero.mp h2' with h3 | h3
    · exact absurd h3 hv
    · exact h3
  · intro hx
    rw [hx]
    ring

theorem spacing_strict (hbar omega De : ℝ) (hh : 0 < hbar) (hw : 0 < omega)
    (hDe : 0 < De) (v : ℕ) :
    MORSE.spacing hbar omega De v < harmonicSpacing hbar omega := by
  have hprod : 0 < hbar * omega := mul_pos hh hw
  have hx : 0 < MORSE.anharmonicity hbar omega De := by
    unfold MORSE.anharmonicity
    positivity
  have hv : (0 : ℝ) < (v : ℝ) + 1 := by positivity
  have hfactor : 1 - 2 * MORSE.anharmonicity hbar omega De * ((v : ℝ) + 1) < 1 := by
    have : 0 < MORSE.anharmonicity hbar omega De * ((v : ℝ) + 1) := mul_pos hx hv
    nlinarith
  unfold MORSE.spacing harmonicSpacing
  calc hbar * omega * (1 - 2 * MORSE.anharmonicity hbar omega De * ((v : ℝ) + 1))
      < hbar * omega * 1 := mul_lt_mul_of_pos_left hfactor hprod
    _ = hbar * omega := mul_one _

/-! ## Limits as the well depth grows -/

theorem energy_limit (hbar omega : ℝ) (v : ℕ) :
    Tendsto (fun De : ℝ => MORSE.epsMorse hbar omega De v) atTop
      (𝓝 (harmonicEnergy hbar omega v)) := by
  have hfun : (fun De : ℝ => MORSE.epsMorse hbar omega De v)
      = fun De : ℝ => harmonicEnergy hbar omega v - (harmonicEnergy hbar omega v) ^ 2 / (4 * De) := by
    funext De
    exact energy_decomposition hbar omega De v
  rw [hfun]
  have hg : Tendsto (fun De : ℝ => (4 : ℝ) * De) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have h0 : Tendsto (fun De : ℝ => (harmonicEnergy hbar omega v) ^ 2 / (4 * De)) atTop (𝓝 0) :=
    hg.const_div_atTop ((harmonicEnergy hbar omega v) ^ 2)
  have h := (tendsto_const_nhds (x := harmonicEnergy hbar omega v)).sub h0
  simpa using h

theorem spacing_limit (hbar omega : ℝ) (v : ℕ) :
    Tendsto (fun De : ℝ => MORSE.spacing hbar omega De v) atTop
      (𝓝 (harmonicSpacing hbar omega)) := by
  have hfun : (fun De : ℝ => MORSE.spacing hbar omega De v)
      = fun De : ℝ => harmonicSpacing hbar omega -
          (harmonicSpacing hbar omega) ^ 2 * ((v : ℝ) + 1) / (2 * De) := by
    funext De
    unfold MORSE.spacing MORSE.anharmonicity harmonicSpacing
    ring
  rw [hfun]
  have hg : Tendsto (fun De : ℝ => (2 : ℝ) * De) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have h0 : Tendsto (fun De : ℝ =>
      (harmonicSpacing hbar omega) ^ 2 * ((v : ℝ) + 1) / (2 * De)) atTop (𝓝 0) :=
    hg.const_div_atTop _
  simpa using ((tendsto_const_nhds (x := harmonicSpacing hbar omega)).sub h0)

theorem bound_exhaustion (mu a hbar : ℝ) (hmu : 0 < mu) (ha : 0 < a) (hh : 0 < hbar)
    (v : ℕ) :
    ∃ D0 : ℝ, ∀ De ≥ D0, v ∈ MORSE.boundSet (MORSE.lambdaParam mu De a hbar) := by
  set t : ℝ := (v : ℝ) + 1 / 2 with htdef
  have ht : 0 < t := by
    have : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
    rw [htdef]; linarith
  set c : ℝ := t * (a * hbar) with hcdef
  have hc : 0 < c := by
    rw [hcdef]
    exact mul_pos ht (mul_pos ha hh)
  have hD0 : 0 < c ^ 2 / (2 * mu) + 1 := by
    have : 0 ≤ c ^ 2 / (2 * mu) := by positivity
    linarith
  refine ⟨c ^ 2 / (2 * mu) + 1, ?_⟩
  intro De hDe
  have hDe_pos : 0 < De := lt_of_lt_of_le hD0 hDe
  unfold MORSE.boundSet
  simp only [Set.mem_ofPred_eq]
  show t < MORSE.lambdaParam mu De a hbar
  unfold MORSE.lambdaParam
  rw [lt_div_iff₀ (mul_pos ha hh)]
  have hsq : c ^ 2 < 2 * mu * De := by
    have h1 : 2 * mu * (c ^ 2 / (2 * mu) + 1) ≤ 2 * mu * De :=
      mul_le_mul_of_nonneg_left hDe (by positivity)
    have hcalc : 2 * mu * (c ^ 2 / (2 * mu) + 1) = c ^ 2 + 2 * mu := by
      field_simp [ne_of_gt hmu]
    nlinarith
  have h2 : c < Real.sqrt (2 * mu * De) := by
    have hsq' : Real.sqrt (c ^ 2) < Real.sqrt (2 * mu * De) :=
      Real.sqrt_lt_sqrt (sq_nonneg c) hsq
    rwa [Real.sqrt_sq (le_of_lt hc)] at hsq'
  simpa [hcdef] using h2

/-! ## Reuse of the FCPOIS Poisson moments -/

theorem fc_moments (M : FCPOIS.DisplacedEqualFrequencyModel) :
    (∑' v : ℕ, (v : ℝ) * M.intensity v = M.S) ∧
    (∑' v : ℕ, ((v : ℝ) - M.S) ^ 2 * M.intensity v = M.S) :=
  ⟨FCPOIS.DisplacedEqualFrequencyModel.tsum_mean M,
   FCPOIS.DisplacedEqualFrequencyModel.tsum_variance M⟩

theorem model_harmonic_limit (M : FCPOIS.DisplacedEqualFrequencyModel) (v : ℕ) :
    Tendsto (fun De : ℝ => MORSE.epsMorse M.hbar M.ω De v) atTop
      (𝓝 (harmonicEnergy M.hbar M.ω v)) :=
  energy_limit M.hbar M.ω v

/-! ## Composite result -/

theorem Result : ResultStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbar omega De v
    exact energy_decomposition hbar omega De v
  · intro hbar omega De v
    exact spacing_factor hbar omega De v
  · intro hbar omega De h v
    exact spacing_harmonic_iff hbar omega De h v
  · intro hbar omega De hh hw hDe v
    exact spacing_strict hbar omega De hh hw hDe v
  · intro hbar omega v
    exact energy_limit hbar omega v
  · intro hbar omega v
    exact spacing_limit hbar omega v
  · intro mu a hbar hmu ha hh v
    exact bound_exhaustion mu a hbar hmu ha hh v
  · intro M
    exact fc_moments M
  · intro M v
    exact model_harmonic_limit M v

/-! ## Concrete witness -/

def witnessStatement : Prop :=
    MORSE.spacing 1 2 10 0 = 2 * (1 - 1 / 10) ∧
    harmonicSpacing 1 2 = 2 ∧
    MORSE.epsMorse 1 2 10 0 < harmonicEnergy 1 2 0 ∧
    FCPOIS.fcIntensity 1 0 = Real.exp (-1)

theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MORSE.spacing MORSE.anharmonicity
    norm_num
  · unfold harmonicSpacing
    norm_num
  · unfold MORSE.epsMorse harmonicEnergy
    norm_num
  · unfold FCPOIS.fcIntensity
    norm_num

end ChemRelation
