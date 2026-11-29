import Definitions

/-!
# Mark–Houwink equation (TH-000047): supporting lemmas

Elementary facts about powers with a real exponent, the uniqueness of the
exponent, and the explicit worlds used as witnesses for the non-emptiness and
non-triviality checks in `Theory.lean`:

* `ideal k α`: the world in which every system has constants $k, \alpha$, so
  that $[\eta] = k\,M_v^{\alpha}$ holds by construction;
* `shifted`: a world with positive intrinsic viscosities $[\eta] = M_v + 1$ that
  obey no power law at all;
* `negK`: a world with $[\eta] = 3 M_v^2$ but $K = -3$, which satisfies the
  log–log form while failing the equation.
-/

namespace MarkHouwink.Proofs

/-! ### Samples with a prescribed molecular weight -/

/-- The sample of molecular weight `r`, for `0 < r`. -/
def sample (r : ℝ) (h : 0 < r) : Sample := ⟨r, h⟩

theorem sample_Mv (r : ℝ) (h : 0 < r) : (sample r h).Mv = r := rfl

/-! ### Powers with a real exponent -/

theorem log_mul_rpow {k m : ℝ} (hk : 0 < k) (hm : 0 < m) (α : ℝ) :
    Real.log (k * m ^ α) = Real.log k + α * Real.log m := by
  rw [Real.log_mul (ne_of_gt hk) (ne_of_gt (Real.rpow_pos_of_pos hm α)), Real.log_rpow hm α]

theorem exp_log_add_rpow {k m : ℝ} (hk : 0 < k) (hm : 0 < m) (α : ℝ) :
    Real.exp (Real.log k + α * Real.log m) = k * m ^ α := by
  rw [Real.exp_add, Real.exp_log hk, Real.rpow_def_of_pos hm α, mul_comm α (Real.log m)]

/-- A positive base other than $1$ determines the exponent. -/
theorem rpow_inj_of_ne_one {m : ℝ} (hm : 0 < m) (hm1 : m ≠ 1) {α α' : ℝ}
    (h : m ^ α = m ^ α') : α = α' := by
  rw [Real.rpow_def_of_pos hm α, Real.rpow_def_of_pos hm α'] at h
  exact mul_left_cancel₀ (Real.log_ne_zero_of_pos_of_ne_one hm hm1) (Real.exp_injective h)

theorem rpow_mul_inv {m α : ℝ} (hm : 0 < m) (hα : α ≠ 0) : (m ^ α) ^ (1 / α) = m := by
  rw [← Real.rpow_mul hm.le, one_div, mul_inv_cancel₀ hα, Real.rpow_one]

theorem one_lt_rpow_iff {m : ℝ} (hm : 1 < m) (α : ℝ) : 1 < m ^ α ↔ 0 < α := by
  have hm0 : 0 < m := lt_trans Real.zero_lt_one hm
  have hL : 0 < Real.log m := Real.log_pos hm
  rw [Real.rpow_def_of_pos hm0, Real.one_lt_exp_iff, mul_pos_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨hL', -⟩)
    · exact h
    · exact absurd hL' (not_lt_of_gt hL)
  · intro h
    exact Or.inl ⟨hL, h⟩

theorem rpow_lt_one_iff {m : ℝ} (hm : 1 < m) (α : ℝ) : m ^ α < 1 ↔ α < 0 := by
  have hm0 : 0 < m := lt_trans Real.zero_lt_one hm
  have hL : 0 < Real.log m := Real.log_pos hm
  rw [Real.rpow_def_of_pos hm0, Real.exp_lt_one_iff, mul_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨hL', -⟩)
    · exact h
    · exact absurd hL' (not_lt_of_gt hL)
  · intro h
    exact Or.inl ⟨hL, h⟩

theorem rpow_eq_one_iff {m : ℝ} (hm : 1 < m) (α : ℝ) : m ^ α = 1 ↔ α = 0 := by
  have hL : Real.log m ≠ 0 := ne_of_gt (Real.log_pos hm)
  have hm0 : 0 < m := lt_trans Real.zero_lt_one hm
  rw [Real.rpow_def_of_pos hm0, Real.exp_eq_one_iff, mul_eq_zero, or_iff_right hL]

theorem rpow_lt_rpow_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x < y)
    {α : ℝ} (hα : 0 < α) : x ^ α < y ^ α := by
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, Real.exp_lt_exp]
  exact mul_lt_mul_of_pos_right ((Real.log_lt_log_iff hx hy).2 hxy) hα

theorem rpow_lt_rpow_of_neg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x < y)
    {α : ℝ} (hα : α < 0) : y ^ α < x ^ α := by
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, Real.exp_lt_exp]
  exact mul_lt_mul_of_neg_right ((Real.log_lt_log_iff hx hy).2 hxy) hα

/-! ### Uniqueness of the exponent under the equation -/

/-- If $[\eta] = k\,M_v^{\alpha} = k'\,M_v^{\alpha'}$ for all samples and
$0 < k$, then $k = k'$ and $\alpha = \alpha'$. -/
theorem holdsWith_unique (eta : System → Sample → ℝ) (s : System) (k α k' α' : ℝ)
    (h : holdsWith eta s k α) (h' : holdsWith eta s k' α') (hk : 0 < k) :
    k = k' ∧ α = α' := by
  have h1 : eta s (sample 1 Real.zero_lt_one) = k := by
    have hx := h (sample 1 Real.zero_lt_one)
    rw [sample_Mv, Real.one_rpow, mul_one] at hx
    exact hx
  have h1' : eta s (sample 1 Real.zero_lt_one) = k' := by
    have hx := h' (sample 1 Real.zero_lt_one)
    rw [sample_Mv, Real.one_rpow, mul_one] at hx
    exact hx
  have h2 : eta s (sample 2 (by norm_num)) = k * 2 ^ α := by
    have hx := h (sample 2 (by norm_num))
    rw [sample_Mv] at hx
    exact hx
  have h2' : eta s (sample 2 (by norm_num)) = k' * 2 ^ α' := by
    have hx := h' (sample 2 (by norm_num))
    rw [sample_Mv] at hx
    exact hx
  have hkk : k = k' := h1.symm.trans h1'
  refine ⟨hkk, ?_⟩
  rw [← hkk] at h2'
  exact rpow_inj_of_ne_one (by norm_num) (by norm_num)
    (mul_left_cancel₀ (ne_of_gt hk) (h2.symm.trans h2'))

/-- Without positivity of the data the exponent is not determined: the zero
measurement satisfies the equation with $k = 0$ and every exponent. -/
theorem holdsWith_zero (eta : System → Sample → ℝ) (h : ∀ s x, eta s x = 0)
    (s : System) (α : ℝ) : holdsWith eta s 0 α := by
  intro x
  rw [h s x, zero_mul]

/-! ### The ideal world with prescribed constants -/

/-- The world in which every system $s$ has constants $k\,s$ and $\alpha\,s$ and
every sample has $[\eta] = k\,s \cdot M_v^{\alpha\,s}$. -/
noncomputable def ideal (k α : System → ℝ) (hk : ∀ s, 0 < k s) : World where
  eta s x := k s * x.Mv ^ α s
  eta_pos s x := mul_pos (hk s) (Real.rpow_pos_of_pos x.Mv_pos _)
  K := k
  a := α

theorem ideal_eta (k α : System → ℝ) (hk : ∀ s, 0 < k s) (s : System) (x : Sample) :
    (ideal k α hk).eta s x = k s * x.Mv ^ α s := rfl

theorem ideal_K (k α : System → ℝ) (hk : ∀ s, 0 < k s) (s : System) :
    (ideal k α hk).K s = k s := rfl

theorem ideal_a (k α : System → ℝ) (hk : ∀ s, 0 < k s) (s : System) :
    (ideal k α hk).a s = α s := rfl

theorem ideal_holds (k α : System → ℝ) (hk : ∀ s, 0 < k s) (s : System) :
    holds (ideal k α hk) s := fun _ => rfl

/-! ### A world obeying no power law -/

/-- A world with $[\eta] = M_v + 1$; its intrinsic viscosities are positive but
follow no power law. -/
noncomputable def shifted : World where
  eta _ x := x.Mv + 1
  eta_pos _ x := by
    dsimp only
    linarith [x.Mv_pos]
  K _ := 2
  a _ := 1

theorem shifted_eta (s : System) (r : ℝ) (h : 0 < r) :
    shifted.eta s (sample r h) = r + 1 := rfl

/-- In the shifted world no constants $k,\alpha$ satisfy the equation. -/
theorem not_holdsWith_shifted (s : System) (k α : ℝ) : ¬ holdsWith shifted.eta s k α := by
  intro h
  have h1 := h (sample 1 Real.zero_lt_one)
  have h2 := h (sample 2 (by norm_num))
  have h3 := h (sample 3 (by norm_num))
  have h6 := h (sample 6 (by norm_num))
  rw [shifted_eta, sample_Mv, Real.one_rpow, mul_one] at h1
  rw [shifted_eta, sample_Mv] at h2 h3 h6
  norm_num only at h1
  subst h1
  rw [show (6 : ℝ) = (2 : ℝ) * (3 : ℝ) by norm_num,
    Real.mul_rpow (by norm_num) (by norm_num)] at h6
  have e2 : (2 : ℝ) ^ α = 3 / 2 := by linarith
  have e3 : (3 : ℝ) ^ α = 2 := by linarith
  rw [e2, e3] at h6
  norm_num at h6

/-! ### A world with negative $K$ that satisfies the log–log form -/

/-- A world with $[\eta] = 3 M_v^2$ but $K = -3$. -/
noncomputable def negK : World where
  eta _ x := 3 * x.Mv ^ (2 : ℝ)
  eta_pos _ x := mul_pos (by norm_num) (Real.rpow_pos_of_pos x.Mv_pos _)
  K _ := -3
  a _ := 2

theorem negK_eta (s : System) (x : Sample) : negK.eta s x = 3 * x.Mv ^ (2 : ℝ) := rfl

theorem negK_K (s : System) : negK.K s = -3 := rfl

theorem negK_a (s : System) : negK.a s = 2 := rfl

/-- The values of the shifted world at $M_v = 1, 2, 3, 6$ are $2, 3, 4, 7$. -/
theorem shifted_values (s : System) :
    shifted.eta s (sample 1 Real.zero_lt_one) = 2
    ∧ shifted.eta s (sample 2 (by norm_num)) = 3
    ∧ shifted.eta s (sample 3 (by norm_num)) = 4
    ∧ shifted.eta s (sample 6 (by norm_num)) = 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [shifted_eta] <;> norm_num

end MarkHouwink.Proofs
