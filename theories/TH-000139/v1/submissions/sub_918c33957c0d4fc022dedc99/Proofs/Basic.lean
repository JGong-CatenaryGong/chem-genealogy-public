import Statements

/-!
# The log-survival transform and the linearisation lemma

This file contains the analytic core of the theory:

* `MemFree.logSurvival_add` — the log-survival `g = -log S` turns the multiplicative
  memoryless equation into Cauchy's additive equation `g (s + t) = g s + g t`;
* `MemFree.additive_continuous_linear` — a function that is additive on `[0, ∞)` and
  continuous there is linear, `f t = t * f 1`.  No monotonicity, differentiability or
  measurability is assumed; continuity on the half-line alone excludes the wild additive
  functions;
* `MemFree.residualRatio_iff_memoryless` — memorylessness is equivalent to the conditional
  survival ratio `Pr (T > s + t | T > s)` being independent of the age `s`.
-/

set_option maxHeartbeats 1200000

namespace MemFree

open Set

/-! ## The log-survival transform -/

/-- `g 0 = -log 1 = 0`. -/
theorem logSurvival_zero (L : SurvivalLaw) : logSurvival L 0 = 0 := by
  unfold logSurvival
  rw [L.apply_zero, Real.log_one]
  ring

/-- Memorylessness becomes additivity of `g = -log S`. -/
theorem logSurvival_add (L : SurvivalLaw) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    logSurvival L (s + t) = logSurvival L s + logSurvival L t := by
  have hs' : L.S s ≠ 0 := ne_of_gt (L.pos s hs)
  have ht' : L.S t ≠ 0 := ne_of_gt (L.pos t ht)
  unfold logSurvival
  rw [L.memoryless s t hs ht, Real.log_mul hs' ht']
  ring

/-- `g = -log S` is continuous on the half-line. -/
theorem logSurvival_continuousOn (L : SurvivalLaw) :
    ContinuousOn (logSurvival L) (Ici 0) := by
  unfold logSurvival
  exact (L.cont.log (fun x hx => ne_of_gt (L.pos x hx))).neg

/-! ## Linearisation of a continuous additive function -/

/-- **Linearisation lemma.**  If `f (s + t) = f s + f t` for all `s, t ≥ 0` and `f` is
continuous on `[0, ∞)`, then `f t = t * f 1` for every `t ≥ 0`.

The proof uses only Cauchy's equation on the non-negative half-line, the scaling law
`f (k / m) = (k / m) * f 1` for natural `k` and positive `m`, and continuity at `t`: the
points `k / m` are dense enough in `[0, ∞)` to pin down every value. -/
theorem additive_continuous_linear {f : ℝ → ℝ}
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s + t) = f s + f t)
    (hcont : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    f t = t * f 1 := by
  have hzero : f 0 = 0 := by
    have h := hadd 0 0 le_rfl le_rfl
    rw [add_zero] at h
    linarith
  -- natural-number scaling
  have hnat : ∀ (n : ℕ) (x : ℝ), 0 ≤ x → f ((n : ℝ) * x) = (n : ℝ) * f x := by
    intro n
    induction n with
    | zero =>
        intro x _
        simp [hzero]
    | succ n ih =>
        intro x hx
        have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
        have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
        have hsplit : (((n : ℝ) + 1) * x) = (n : ℝ) * x + x := by ring
        rw [hcast, hsplit, hadd _ _ hnx hx, ih x hx]
        ring
  -- reciprocal scaling at `1`
  have hrecip : ∀ n : ℕ, 0 < n → f (1 / (n : ℝ)) = f 1 / (n : ℝ) := by
    intro n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hx : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have h := hnat n (1 / (n : ℝ)) hx
    have hmul : ((n : ℝ)) * (1 / (n : ℝ)) = 1 := by field_simp
    rw [hmul] at h
    rw [eq_div_iff (ne_of_gt hnR), mul_comm, ← h]
  -- rational scaling with natural numerator and positive natural denominator
  have hfrac : ∀ (k n : ℕ), 0 < n → f ((k : ℝ) / (n : ℝ)) = ((k : ℝ) / (n : ℝ)) * f 1 := by
    intro k n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hx : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have h1 : (k : ℝ) / (n : ℝ) = (k : ℝ) * (1 / (n : ℝ)) := by field_simp
    rw [h1, hnat k (1 / (n : ℝ)) hx, hrecip n hn]
    field_simp
  -- epsilon-delta argument
  refine eq_of_forall_dist_le ?_
  intro ε hε
  rw [Real.dist_eq]
  set c : ℝ := |f 1| + 1 with hc
  have hcpos : 0 < c := by positivity
  have hcne : c ≠ 0 := ne_of_gt hcpos
  have hη : (0 : ℝ) < ε / (2 * c) := by positivity
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ :=
    (Metric.continuousWithinAt_iff.mp (hcont t ht)) (ε / 2) (by linarith)
  set δ : ℝ := min δ₀ (ε / (2 * c)) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; exact lt_min hδ₀pos hη
  have hδ_le₀ : δ ≤ δ₀ := by rw [hδdef]; exact min_le_left _ _
  have hδ_le : δ ≤ ε / (2 * c) := by rw [hδdef]; exact min_le_right _ _
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδpos
  -- the denominator `m = n + 1` and the test point `x = k / m`
  have hmR : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
  have hminv : 1 / ((n : ℝ) + 1) < δ := hn
  set k : ℕ := Nat.floor (((n : ℝ) + 1) * t) with hkdef
  have hmt_nonneg : 0 ≤ ((n : ℝ) + 1) * t := by positivity
  have hk_le : (k : ℝ) ≤ ((n : ℝ) + 1) * t := Nat.floor_le hmt_nonneg
  have hk_lt : ((n : ℝ) + 1) * t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  set x : ℝ := (k : ℝ) / ((n : ℝ) + 1) with hxdef
  have hx_nonneg : 0 ≤ x := by
    rw [hxdef]
    positivity
  have hx_le : x ≤ t := by
    rw [hxdef, div_le_iff₀ hmR]
    simpa [mul_comm] using hk_le
  have ht_lt : t < x + 1 / ((n : ℝ) + 1) := by
    rw [hxdef, ← add_div, lt_div_iff₀ hmR]
    simpa [mul_comm] using hk_lt
  have habs : |x - t| < 1 / ((n : ℝ) + 1) := by
    have h1 : |x - t| = t - x := by
      rw [abs_of_nonpos (by linarith : x - t ≤ 0)]
      ring
    rw [h1]
    linarith
  have hx_dist : dist x t < δ := by
    rw [Real.dist_eq]
    exact lt_trans habs hminv
  have hx_mem : x ∈ Ici (0 : ℝ) := hx_nonneg
  have hclose : dist (f x) (f t) < ε / 2 := hδ₀ hx_mem (by linarith)
  have hfx : f x = x * f 1 := by
    rw [hxdef]
    have h := hfrac k (n + 1) (Nat.succ_pos n)
    push_cast at h ⊢
    exact h
  -- the survival-side error term
  have hterm : dist (f x) (t * f 1) ≤ ε / 2 := by
    rw [hfx, Real.dist_eq, ← sub_mul, abs_mul]
    have hsmall : 1 / ((n : ℝ) + 1) ≤ ε / (2 * c) := le_of_lt (lt_of_lt_of_le hminv hδ_le)
    have h2 : |f 1| ≤ c := by
      rw [hc]
      linarith [abs_nonneg (f 1)]
    have hstep1 : |x - t| * |f 1| ≤ (1 / ((n : ℝ) + 1)) * |f 1| :=
      mul_le_mul_of_nonneg_right (le_of_lt habs) (abs_nonneg (f 1))
    have hstep2 : (1 / ((n : ℝ) + 1)) * |f 1| ≤ (ε / (2 * c)) * c :=
      mul_le_mul hsmall h2 (abs_nonneg (f 1)) (by positivity)
    have hstep3 : (ε / (2 * c)) * c = ε / 2 := by field_simp
    linarith [hstep1, hstep2, hstep3]
  calc |f t - t * f 1| = dist (f t) (t * f 1) := (Real.dist_eq _ _).symm
    _ ≤ dist (f t) (f x) + dist (f x) (t * f 1) := dist_triangle _ _ _
    _ ≤ ε := by
        have hsum : dist (f t) (f x) + dist (f x) (t * f 1) < ε / 2 + ε / 2 := by
          rw [dist_comm (f t) (f x)]
          linarith
        linarith

/-! ## The conditional-survival form of memorylessness -/

/-- Memorylessness is equivalent to the conditional survival ratio `S (s + t) / S s` being
independent of the age `s`, i.e. to `Pr (T > s + t | T > s) = Pr (T > t)`. -/
theorem residualRatio_iff_memoryless (L : SurvivalLaw) :
    ResidualRatioStatement L ↔
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → L.S (s + t) = L.S s * L.S t := by
  constructor
  · intro h s t hs ht
    have hpos : L.S s ≠ 0 := ne_of_gt (L.pos s hs)
    have hst := h s t hs ht
    unfold residualRatio at hst
    rw [div_eq_iff hpos] at hst
    rw [hst, mul_comm]
  · intro h s t hs ht
    have hpos : L.S s ≠ 0 := ne_of_gt (L.pos s hs)
    unfold residualRatio
    rw [h s t hs ht]
    field_simp

end MemFree
