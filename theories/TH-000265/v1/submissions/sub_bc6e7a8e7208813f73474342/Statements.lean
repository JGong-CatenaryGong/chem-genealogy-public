/-
Main results for TH-000265: RRKM Microcanonical Unimolecular Rate and Threshold.

The card's rate law is represented by `RRKM.rate` and stated in
`RRKM.rrkm_rate_law`.  Besides the two energy regimes of the card, the theorem
records two consequences in the allowed regime `E0 < E` and `ρ(E) > 0`: positivity
of the rate is equivalent to positivity of the transition-state sum of states at
the excess energy `E - E0`, and the rate is the unique solution of
`r * h * ρ(E) = N^‡(E - E0)`.

The state-counting properties `RRKM.tsSum_mono`, `RRKM.tsSum_eq_zero_iff`,
`RRKM.tsSum_eq_card_of_ge`, and `RRKM.tsSum_pathLift` make the state-counting
content of the card explicit without adding any physical premise beyond it.
-/
import Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace RRKM

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ### Elementary properties of the step counting function `Θ` -/

/-- `Θ` is nonnegative. -/
theorem theta_nonneg (x : ℝ) : 0 ≤ theta x := by
  unfold theta
  split_ifs <;> norm_num

/-- `Θ` is bounded above by `1`. -/
theorem theta_le_one (x : ℝ) : theta x ≤ 1 := by
  unfold theta
  split_ifs <;> norm_num

/-- `Θ(x) = 0` exactly when `x < 0`. -/
theorem theta_eq_zero_iff (x : ℝ) : theta x = 0 ↔ x < 0 := by
  unfold theta
  by_cases h : 0 ≤ x
  · simp [h]
  · have hx : x < 0 := lt_of_not_ge h
    simp [h, hx]

/-- `Θ(x) = 1` exactly when `0 ≤ x`. -/
theorem theta_eq_one_iff (x : ℝ) : theta x = 1 ↔ 0 ≤ x := by
  unfold theta
  by_cases h : 0 ≤ x
  · simp [h]
  · have hx : x < 0 := lt_of_not_ge h
    simp [h]

/-- `Θ` is monotone. -/
theorem theta_mono {x y : ℝ} (h : x ≤ y) : theta x ≤ theta y := by
  unfold theta
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := le_trans hx h
    simp [hx, hy]
  · simp [hx]
    split_ifs <;> norm_num

/-! ### The transition-state sum of states -/

/-- The transition-state sum of states is nonnegative. -/
theorem tsSum_nonneg (C : Channel ι) (ε : ℝ) : 0 ≤ tsSum C ε := by
  unfold tsSum
  exact Finset.sum_nonneg (fun j _ => theta_nonneg _)

/-- The transition-state sum of states is bounded by the number of listed levels. -/
theorem tsSum_le_card (C : Channel ι) (ε : ℝ) :
    tsSum C ε ≤ Fintype.card ι := by
  unfold tsSum
  calc (∑ j : ι, theta (ε - C.tsEnergy j)) ≤ ∑ _j : ι, (1 : ℝ) := by
        exact Finset.sum_le_sum (fun j _ => theta_le_one _)
    _ = Fintype.card ι := by simp

/-- The transition-state sum of states is monotone nondecreasing in the excess
energy `ε`. -/
theorem tsSum_mono (C : Channel ι) : Monotone (tsSum C) := by
  intro ε ε' h
  unfold tsSum
  exact Finset.sum_le_sum (fun j _ => theta_mono (sub_le_sub_right h (C.tsEnergy j)))

/-- The transition-state sum of states vanishes exactly when the excess energy is
below every transition-state level (with `Θ(0) = 1`). -/
theorem tsSum_eq_zero_iff (C : Channel ι) (ε : ℝ) :
    tsSum C ε = 0 ↔ ∀ j, ε < C.tsEnergy j := by
  unfold tsSum
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => theta_nonneg _)]
  constructor
  · intro h j
    have h0 : ε - C.tsEnergy j < 0 :=
      (theta_eq_zero_iff _).mp (h j (Finset.mem_univ j))
    rwa [sub_lt_iff_lt_add', add_zero] at h0
  · intro h j _
    exact (theta_eq_zero_iff _).mpr (by
      rw [sub_lt_iff_lt_add', add_zero]
      exact h j)

/-- If the excess energy is at least every transition-state level, the
transition-state sum of states equals the number of listed levels. -/
theorem tsSum_eq_card_of_ge (C : Channel ι) {ε : ℝ} (h : ∀ j, C.tsEnergy j ≤ ε) :
    tsSum C ε = Fintype.card ι := by
  unfold tsSum
  have h1 : ∀ j : ι, theta (ε - C.tsEnergy j) = 1 := by
    intro j
    rw [theta_eq_one_iff]
    exact sub_nonneg.mpr (h j)
  simp [h1]

/-- Path degeneracy: duplicating every transition-state level `d` times multiplies
the transition-state sum of states by `d`. -/
theorem tsSum_pathLift (C : Channel ι) (d : ℕ) (ε : ℝ) :
    tsSum (C.pathLift d) ε = (d : ℝ) * tsSum C ε := by
  unfold tsSum Channel.pathLift
  rw [Fintype.sum_prod_type]
  have hinner : ∀ i : ι,
      (∑ k : Fin d, theta (ε - C.tsEnergy i)) = (d : ℝ) * theta (ε - C.tsEnergy i) := by
    intro i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.mul_sum]

/-! ### The rate law -/

/-- Below threshold the RRKM rate vanishes. -/
theorem rate_eq_zero_of_lt (C : Channel ι) {E : ℝ} (hE : E < C.threshold) :
    rate C E = 0 := by
  unfold rate
  simp [hE]

/-- Above threshold, with positive reactant density, the RRKM rate equals the
transition-state sum of states at excess energy `E - E0` divided by `h ρ(E)`. -/
theorem rate_eq_formula (C : Channel ι) {E : ℝ} (hE : C.threshold < E)
    (_hρ : 0 < C.density E) :
    rate C E = tsSum C (E - C.threshold) / (C.constants.h * C.density E) := by
  unfold rate
  have hnot : ¬ E < C.threshold := not_lt.mpr (le_of_lt hE)
  simp [hnot]

/-- Above threshold, the rate is nonnegative whenever the density is
nonnegative. -/
theorem rate_nonneg (C : Channel ι) {E : ℝ} (hE : C.threshold < E)
    (hρ : 0 ≤ C.density E) : 0 ≤ rate C E := by
  unfold rate
  have hnot : ¬ E < C.threshold := not_lt.mpr (le_of_lt hE)
  simp only [hnot, ite_false]
  exact div_nonneg (tsSum_nonneg C _) (mul_nonneg C.constants.h_pos.le hρ)

/-- Above threshold and with positive reactant density, the rate is positive
exactly when the transition-state sum of states at the excess energy is positive. -/
theorem rate_pos_iff (C : Channel ι) {E : ℝ} (hE : C.threshold < E)
    (hρ : 0 < C.density E) :
    0 < rate C E ↔ 0 < tsSum C (E - C.threshold) := by
  rw [rate_eq_formula C hE hρ]
  have hden : 0 < C.constants.h * C.density E := mul_pos C.constants.h_pos hρ
  exact div_pos_iff_of_pos_right hden

/-- Above threshold and with positive reactant density, the rate is zero exactly
when the transition-state sum of states at the excess energy is zero. -/
theorem rate_eq_zero_iff (C : Channel ι) {E : ℝ} (hE : C.threshold < E)
    (hρ : 0 < C.density E) :
    rate C E = 0 ↔ tsSum C (E - C.threshold) = 0 := by
  have hden : C.constants.h * C.density E ≠ 0 :=
    (mul_pos C.constants.h_pos hρ).ne'
  rw [rate_eq_formula C hE hρ, div_eq_zero_iff]
  simp [hden]

/-- Above threshold and with positive reactant density, if no transition-state
level is open at the excess energy, the rate is zero. -/
theorem rate_eq_zero_of_no_open_level (C : Channel ι) {E : ℝ} (hE : C.threshold < E)
    (hρ : 0 < C.density E)
    (hno : ∀ j, E - C.threshold < C.tsEnergy j) : rate C E = 0 := by
  rw [rate_eq_zero_iff C hE hρ]
  exact (tsSum_eq_zero_iff C (E - C.threshold)).mpr hno

/-- Above threshold and with positive reactant density, if every transition-state
level is open at the excess energy, the rate is the level count divided by
`h ρ(E)`. -/
theorem rate_eq_card_of_ge (C : Channel ι) {E : ℝ} (hE : C.threshold < E)
    (hρ : 0 < C.density E)
    (hopen : ∀ j, C.tsEnergy j ≤ E - C.threshold) :
    rate C E = (Fintype.card ι : ℝ) / (C.constants.h * C.density E) := by
  rw [rate_eq_formula C hE hρ, tsSum_eq_card_of_ge C hopen]

/-- Above threshold and with positive reactant density, the rate is the unique
solution of `r * h * ρ(E) = N^‡(E - E0)`. -/
theorem rate_unique (C : Channel ι) {E r : ℝ} (hE : C.threshold < E)
    (hρ : 0 < C.density E)
    (hr : r * (C.constants.h * C.density E) = tsSum C (E - C.threshold)) :
    r = rate C E := by
  rw [rate_eq_formula C hE hρ]
  have hden : C.constants.h * C.density E ≠ 0 :=
    (mul_pos C.constants.h_pos hρ).ne'
  rw [eq_div_iff hden]
  exact hr

/-- **RRKM rate law (TH-000265).**  For a single unimolecular channel in a fixed
conserved-symmetry sector:

* for `E < E0` the microcanonical rate is zero;
* for `E > E0` with `ρ(E) > 0` the rate is `N^‡(E - E0) / (h ρ(E))`;
* in that regime the rate is positive exactly when the transition-state sum of
  states at the excess energy is positive;
* in that regime the rate is the unique solution of `r * h * ρ(E) = N^‡(E - E0)`.

The statement carries no tunnelling, recrossing, collisional activation,
master-equation relaxation, or thermal averaging; see the Theory Card. -/
theorem rrkm_rate_law (C : Channel ι) (E : ℝ) :
    (E < C.threshold → rate C E = 0) ∧
    (C.threshold < E → 0 < C.density E →
      rate C E = tsSum C (E - C.threshold) / (C.constants.h * C.density E)) ∧
    (C.threshold < E → 0 < C.density E →
      (0 < rate C E ↔ 0 < tsSum C (E - C.threshold))) ∧
    (C.threshold < E → 0 < C.density E → ∀ r : ℝ,
      r * (C.constants.h * C.density E) = tsSum C (E - C.threshold) →
        r = rate C E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hE
    exact rate_eq_zero_of_lt C hE
  · intro hE hρ
    exact rate_eq_formula C hE hρ
  · intro hE hρ
    exact rate_pos_iff C hE hρ
  · intro hE hρ r hr
    exact rate_unique C hE hρ hr

end

end RRKM
