import Proofs.Basic

/-!
# The main theorems: uniqueness of the exponential survival law

* `MemFree.unique_exponential` — the memoryless survival equation, continuity and the
  probability bound force `S t = exp (-(lam * t))` for a **unique** rate `lam ≥ 0`;
* `MemFree.lambda_zero_iff` — the degenerate case `lam = 0` is exactly the improper law
  `S ≡ 1`;
* `MemFree.lambda_pos_of_proper` — a proper lifetime law (`S t₀ < 1` for some `t₀ > 0`) has a
  strictly positive rate;
* `MemFree.hazard_constant` — the hazard rate `f / S = -S' / S` of the exponential law is the
  constant `lam`;
* `MemFree.firstOrder_fraction_age_independent` and `MemFree.firstOrder_halfLife` — the
  chemistry-facing corollaries: the fraction of a first-order decaying species that survives
  an extra time `s` does not depend on the elapsed age, and one half-life always removes
  exactly half of the material.
-/

set_option maxHeartbeats 1200000

namespace MemFree

open Set
open ChemLean.Kernel

/-! ## The main uniqueness theorem -/

/-- The log-survival is non-negative: it is `-log S` with `S ≤ 1`. -/
theorem logSurvival_nonneg (L : SurvivalLaw) : 0 ≤ logSurvival L 1 := by
  unfold logSurvival
  rw [neg_nonneg]
  exact Real.log_nonpos (le_of_lt (L.pos 1 zero_le_one)) (L.prob_le_one 1 zero_le_one)

/-- **Main theorem.**  A continuous survival function on `[0, ∞)` with full support, bounded
by one, and satisfying the memoryless equation is exponential, and the rate is unique. -/
theorem unique_exponential (L : SurvivalLaw) : UniquenessStatement L := by
  have hlin : ∀ t : ℝ, 0 ≤ t → logSurvival L t = t * logSurvival L 1 :=
    fun t ht =>
      additive_continuous_linear (fun s t hs ht => logSurvival_add L hs ht)
        (logSurvival_continuousOn L) ht
  refine ⟨logSurvival L 1, ⟨logSurvival_nonneg L, ?_⟩, ?_⟩
  · intro t ht
    have hpos : 0 < L.S t := L.pos t ht
    have hkey : Real.log (L.S t) = -(logSurvival L t) := by
      unfold logSurvival
      ring
    calc L.S t = Real.exp (Real.log (L.S t)) := (Real.exp_log hpos).symm
      _ = Real.exp (-(logSurvival L t)) := by rw [hkey]
      _ = Real.exp (-(logSurvival L 1 * t)) := by
            rw [hlin t ht]
            congr 1
            ring
      _ = expSurvival (logSurvival L 1) t := rfl
  · intro lam hlam
    obtain ⟨-, hS⟩ := hlam
    have h1 : Real.log (L.S 1) = -(lam * 1) := by
      rw [hS 1 zero_le_one]
      unfold expSurvival
      rw [Real.log_exp]
    unfold logSurvival
    rw [h1]
    ring

/-- Unpacked form of the main theorem: no hypothesis is hidden inside the `SurvivalLaw`
structure — continuity on `[0, ∞)`, full support, the memoryless equation and the probability
bound are all stated explicitly. -/
theorem unique_exponential_of_hypotheses {S : ℝ → ℝ}
    (hcont : ContinuousOn S (Ici 0))
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < S t)
    (hmem : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = S s * S t)
    (hle : ∀ t : ℝ, 0 ≤ t → S t ≤ 1) :
    ∃! lam : ℝ, 0 ≤ lam ∧ ∀ t : ℝ, 0 ≤ t → S t = expSurvival lam t :=
  unique_exponential ⟨S, hcont, hpos, hmem, hle⟩

/-- A rate `lam ≥ 0` with `S t = e^{-lam t}` exists: the first component of the main
theorem. -/
theorem exists_rate (L : SurvivalLaw) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ t : ℝ, 0 ≤ t → L.S t = expSurvival lam t := by
  obtain ⟨lam, hlam, -⟩ := unique_exponential L
  exact ⟨lam, hlam⟩

/-! ## The degenerate case `lam = 0` -/

/-- If the rate vanishes, the survival law is the improper law `S ≡ 1`. -/
theorem survival_eq_one_of_logSurvival_one_eq_zero (L : SurvivalLaw)
    (h : logSurvival L 1 = 0) : ∀ t : ℝ, 0 ≤ t → L.S t = 1 := by
  intro t ht
  have hlin : logSurvival L t = t * logSurvival L 1 :=
    additive_continuous_linear (fun s t hs ht => logSurvival_add L hs ht)
      (logSurvival_continuousOn L) ht
  have hzero : logSurvival L t = 0 := by rw [hlin, h, mul_zero]
  have hlog : Real.log (L.S t) = 0 := by
    unfold logSurvival at hzero
    linarith
  calc L.S t = Real.exp (Real.log (L.S t)) := (Real.exp_log (L.pos t ht)).symm
    _ = 1 := by rw [hlog, Real.exp_zero]

/-- Conversely, the improper law `S ≡ 1` has vanishing rate. -/
theorem logSurvival_one_eq_zero_of_survival_eq_one (L : SurvivalLaw)
    (h : ∀ t : ℝ, 0 ≤ t → L.S t = 1) : logSurvival L 1 = 0 := by
  have h1 : L.S 1 = 1 := h 1 zero_le_one
  unfold logSurvival
  rw [h1, Real.log_one]
  ring

/-- Card: `lam = 0` is exactly the improper infinite lifetime `S ≡ 1`, not a probability law. -/
theorem lambda_zero_iff (L : SurvivalLaw) :
    logSurvival L 1 = 0 ↔ ∀ t : ℝ, 0 ≤ t → L.S t = 1 :=
  ⟨survival_eq_one_of_logSurvival_one_eq_zero L, logSurvival_one_eq_zero_of_survival_eq_one L⟩

/-- A proper lifetime law has a strictly positive rate. -/
theorem lambda_pos_of_proper (L : SurvivalLaw) (h : ProperLifetimeStatement L) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ t : ℝ, 0 ≤ t → L.S t = expSurvival lam t := by
  obtain ⟨t₀, ht₀, hlt⟩ := h
  obtain ⟨lam, hnn, hS⟩ := exists_rate L
  have hne : lam ≠ 0 := by
    intro hzero
    have h1 : L.S t₀ = 1 := by
      rw [hS t₀ (le_of_lt ht₀), hzero]
      simp [expSurvival]
    linarith
  exact ⟨lam, lt_of_le_of_ne hnn (Ne.symm hne), hS⟩

/-! ## Constant hazard rate -/

/-- The exponential survival function has derivative `-f`, where `f` is the exponential
density. -/
theorem expSurvival_hasDerivAt (lam t : ℝ) :
    HasDerivAt (expSurvival lam) (-(expDensity lam t)) t := by
  have hinner : HasDerivAt (fun u : ℝ => -(lam * u)) (-lam) t := by
    have h := (hasDerivAt_id t).const_mul (-lam)
    simpa [neg_mul] using h
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(lam * u)))
      (Real.exp (-(lam * t)) * (-lam)) t :=
    hinner.exp
  have h3 : Real.exp (-(lam * t)) * (-lam) = -(expDensity lam t) := by
    unfold expDensity
    ring
  rw [← h3]
  exact h2

/-- The density is `lam` times the survival function. -/
theorem expDensity_eq_mul_survival (lam t : ℝ) :
    expDensity lam t = lam * expSurvival lam t := by
  unfold expDensity expSurvival
  ring

/-- `-S' / S = lam`: the hazard rate of the exponential law is the constant `lam`. -/
theorem hazardRate_expSurvival (lam t : ℝ) : hazardRate (expSurvival lam) t = lam := by
  have hderiv : deriv (expSurvival lam) t = -(expDensity lam t) :=
    (expSurvival_hasDerivAt lam t).deriv
  have hS : expSurvival lam t ≠ 0 := ne_of_gt (expSurvival_pos lam t)
  unfold hazardRate
  rw [hderiv, expDensity_eq_mul_survival, neg_neg, mul_div_cancel_right₀ lam hS]

/-- Card: the exponential law has the constant hazard rate `lam`, both as `-S'/S` and as
`f/S`. -/
theorem hazard_constant (lam : ℝ) : ConstantHazardStatement lam := by
  refine ⟨fun t _ => hazardRate_expSurvival lam t, ?_⟩
  intro t
  rw [expDensity_eq_mul_survival, mul_div_cancel_right₀ lam (ne_of_gt (expSurvival_pos lam t))]

/-! ## Conditional survival and the rate map -/

/-- Card: memorylessness is exactly the statement that the conditional survival probability
`Pr (T > s + t | T > s)` does not depend on the age `s`. -/
theorem residualRatio_eq_survival (L : SurvivalLaw) : ResidualRatioStatement L :=
  (residualRatio_iff_memoryless L).mpr L.memoryless

/-- Distinct rates give distinct survival laws: the classification by `lam` is injective. -/
theorem expSurvival_injective : Function.Injective expSurvival := by
  intro lam mu h
  have h1 := congrFun h 1
  simp only [expSurvival] at h1
  have h2 := Real.exp_injective h1
  linarith

/-! ## Chemistry: first-order decay -/

/-- Card-facing corollary: in a first-order decay the fraction surviving an extra time `s`
is `e^{-k s}`, independent of the elapsed age `t`. -/
theorem firstOrder_fraction_age_independent (c₀ k : ℝ) (hc : c₀ ≠ 0) (t s : ℝ) :
    remainingFraction c₀ k t s = Real.exp (-(k * s)) := by
  show (c₀ * Real.exp (-(k * (t + s)))) / (c₀ * Real.exp (-(k * t))) = Real.exp (-(k * s))
  have hA : Real.exp (-(k * (t + s))) = Real.exp (-(k * s)) * Real.exp (-(k * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hA]
  field_simp

/-- The same age-independence read directly on the kernel trajectory
`ChemLean.Kernel.ConcentrationTrajectory` produced by `firstOrderTrajectory`. -/
theorem firstOrder_trajectory_fraction (c₀ k : ℝ) (hc : c₀ ≠ 0) (t s : ℝ) :
    (firstOrderTrajectory c₀ k).conc (t + s) / (firstOrderTrajectory c₀ k).conc t
      = Real.exp (-(k * s)) := by
  rw [← remainingFraction_eq_trajectory]
  exact firstOrder_fraction_age_independent c₀ k hc t s

/-- Card-facing corollary: after one half-life exactly half of the material remains, at every
age `t`; this reuses the kernel's `ArrheniusInterface.firstOrderHalfLife`. -/
theorem firstOrder_halfLife (c₀ k : ℝ) (hk : 0 < k) (t : ℝ) :
    (firstOrderTrajectory c₀ k).conc
        (t + ArrheniusInterface.firstOrderHalfLife k)
      = (firstOrderTrajectory c₀ k).conc t / 2 := by
  show c₀ * Real.exp (-(k * (t + Real.log 2 / k)))
      = (c₀ * Real.exp (-(k * t))) / 2
  have harg : -(k * (t + Real.log 2 / k)) = -(k * t) + -(Real.log 2) := by
    field_simp
    ring
  have h2 : Real.exp (-(Real.log 2)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [harg, Real.exp_add, h2]
  ring

/-! ## Non-vacuity -/

/-- Non-vacuity of the theory: the exponential family inhabits the model class, the rate map
is injective, and the degenerate member `lam = 0` really is a member. -/
theorem nontriviality : NontrivialityStatement := by
  refine ⟨⟨expSurvivalLaw 1 zero_le_one, ?_⟩, expSurvival_injective, ?_, ?_⟩
  · show expSurvival 1 1 = Real.exp (-1)
    unfold expSurvival
    norm_num
  · show expSurvival 0 5 = 1
    unfold expSurvival
    norm_num
  · exact hazardRate_expSurvival 0 3

end MemFree
