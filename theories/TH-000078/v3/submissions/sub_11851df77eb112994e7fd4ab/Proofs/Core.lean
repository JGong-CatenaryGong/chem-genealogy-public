/-
  Theory TH-000078 — Fletcher–Reeves Conjugate-Gradient Geometry Optimization
  Proof core.

  This module proves the Euclidean algebra behind the Fletcher–Reeves
  recurrence and the order-theoretic consequences of the one-dimensional line
  minimization.  The results are:

  * `dot` is symmetric and linear in its first argument;
  * `normSq` is non-negative, vanishes exactly at the zero vector, and is
    strictly positive at non-zero vectors;
  * the Fletcher–Reeves coefficient `β_k` is non-negative, equals `1` when the
    current and previous gradients coincide, and vanishes exactly when the
    current gradient vanishes;
  * `d₁ = -g₁` is a descent direction, with strict descent for `g₁ ≠ 0`;
  * under the orthogonality `g_kᵀ d_{k-1} = 0`, the Fletcher–Reeves direction
    `d_k = -g_k + β_k d_{k-1}` satisfies `g_kᵀ d_k = -‖g_k‖² ≤ 0`, with strict
    descent for `g_k ≠ 0`;
  * a line-minimizing step never increases the potential, and if some positive
    step along the direction strictly lowers the potential then the chosen step
    is strictly positive and the configuration actually changes.

  理论卡 TH-000078 —— Fletcher–Reeves 共轭梯度几何优化，证明核心。

  本模块证明 Fletcher–Reeves 递推背后的欧氏代数以及一维直线极小化的序论结论：

  * `dot` 对称且对第一个变量线性；
  * `normSq` 非负、恰在零向量处为零，并在非零向量处严格为正；
  * Fletcher–Reeves 系数 `β_k` 非负，当前梯度与前一梯度相同时等于 `1`，
    并恰在当前梯度为零时为零；
  * `d₁ = -g₁` 是下降方向，`g₁ ≠ 0` 时严格下降；
  * 在正交性 `g_kᵀ d_{k-1} = 0` 下，Fletcher–Reeves 方向
    `d_k = -g_k + β_k d_{k-1}` 满足 `g_kᵀ d_k = -‖g_k‖² ≤ 0`，
    `g_k ≠ 0` 时严格下降；
  * 直线极小化步长永不增大势能；若沿该方向存在严格降低势能的正步长，则所选
    步长严格为正且构型确实发生改变。
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section

namespace FRCG

/-! ## Dot-product algebra / 点积代数 -/

/-- The Euclidean dot product is symmetric.

欧氏点积是对称的。 -/
lemma dot_comm {n : ℕ} (x y : Vec n) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))

/-- The Euclidean dot product is additive in its first argument.

欧氏点积对第一个变量可加。 -/
lemma dot_add_left {n : ℕ} (x y z : Vec n) : dot (x + y) z = dot x z + dot y z := by
  unfold dot
  simp [add_mul, Finset.sum_add_distrib]

/-- The Euclidean dot product is homogeneous in its first argument.

欧氏点积对第一个变量齐次。 -/
lemma dot_smul_left {n : ℕ} (c : ℝ) (x y : Vec n) : dot (c • x) y = c * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The Euclidean dot product is additive in its second argument.

欧氏点积对第二个变量可加。 -/
lemma dot_add_right {n : ℕ} (x y z : Vec n) : dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm x (y + z), dot_add_left, dot_comm y x, dot_comm z x]

/-- The Euclidean dot product is homogeneous in its second argument.

欧氏点积对第二个变量齐次。 -/
lemma dot_smul_right {n : ℕ} (c : ℝ) (x y : Vec n) : dot x (c • y) = c * dot x y := by
  rw [dot_comm x (c • y), dot_smul_left, dot_comm y x]

/-- Negating the first argument negates the dot product.

对第一个变量取负使点积取负。 -/
lemma dot_neg_left {n : ℕ} (x y : Vec n) : dot (-x) y = - dot x y := by
  have h := dot_smul_left (-1 : ℝ) x y
  have hx : (-1 : ℝ) • x = -x := by funext i; simp
  rw [hx] at h
  simpa using h

/-- Negating the second argument negates the dot product.

对第二个变量取负使点积取负。 -/
lemma dot_neg_right {n : ℕ} (x y : Vec n) : dot x (-y) = - dot x y := by
  have h := dot_smul_right (-1 : ℝ) x y
  have hy : (-1 : ℝ) • y = -y := by funext i; simp
  rw [hy] at h
  simpa using h

/-! ## Squared norms / 平方范数 -/

/-- The squared Euclidean norm is non-negative.

平方欧氏范数非负。 -/
lemma normSq_nonneg {n : ℕ} (x : Vec n) : 0 ≤ normSq x := by
  unfold normSq dot
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

/-- The squared Euclidean norm vanishes exactly at the zero vector.

平方欧氏范数恰在零向量处为零。 -/
lemma normSq_eq_zero_iff {n : ℕ} (x : Vec n) : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h' : ∀ i ∈ Finset.univ, x i = 0 :=
      (Finset.sum_mul_self_eq_zero_iff (s := Finset.univ) (f := x)).mp (by
        simpa [normSq, dot] using h)
    funext i
    exact h' i (Finset.mem_univ i)
  · intro h
    subst h
    simp [normSq, dot]

/-- The squared Euclidean norm is strictly positive at a non-zero vector.

非零向量的平方欧氏范数严格为正。 -/
lemma normSq_pos {n : ℕ} {x : Vec n} (h : x ≠ 0) : 0 < normSq x := by
  rcases lt_or_eq_of_le (normSq_nonneg x) with hlt | heq
  · exact hlt
  · exfalso
    exact h ((normSq_eq_zero_iff x).mp heq.symm)

/-- The squared Euclidean norm of the zero vector is zero.

零向量的平方欧氏范数为零。 -/
lemma normSq_zero {n : ℕ} : normSq (0 : Vec n) = 0 := by
  simp [normSq, dot]

/-- The initial direction `d₁ = -g₁` has inner product `g₁ᵀ d₁ = -‖g₁‖²`.

初始方向 `d₁ = -g₁` 满足内积 `g₁ᵀ d₁ = -‖g₁‖²`。 -/
lemma dot_initialDir {n : ℕ} (g : Vec n) : dot g (initialDir g) = - normSq g := by
  unfold initialDir normSq
  rw [dot_neg_right]

/-- At a non-zero gradient the initial Fletcher–Reeves direction strictly lowers
the gradient: `g₁ᵀ d₁ = -‖g₁‖² < 0`.

在非零梯度处，初始 Fletcher–Reeves 方向使梯度内积严格为负：
`g₁ᵀ d₁ = -‖g₁‖² < 0`。 -/
lemma dot_initialDir_neg {n : ℕ} {g : Vec n} (hg : g ≠ 0) : dot g (initialDir g) < 0 := by
  rw [dot_initialDir]
  linarith [normSq_pos hg]

/-! ## Fletcher–Reeves coefficient / Fletcher–Reeves 系数 -/

/-- The Fletcher–Reeves coefficient is non-negative whenever the previous
squared gradient is positive.

当前一平方梯度为正时，Fletcher–Reeves 系数非负。 -/
lemma frBeta_nonneg {n : ℕ} {gprev g : Vec n} (hgprev : 0 < normSq gprev) :
    0 ≤ frBeta gprev g := by
  unfold frBeta
  exact div_nonneg (normSq_nonneg g) (le_of_lt hgprev)

/-- If the current and previous gradients coincide with non-zero squared norm,
the Fletcher–Reeves coefficient is exactly `1`.

若当前与前一梯度相同且平方范数非零，Fletcher–Reeves 系数恰为 `1`。 -/
lemma frBeta_self {n : ℕ} {g : Vec n} (hg : normSq g ≠ 0) : frBeta g g = 1 := by
  unfold frBeta
  exact div_self hg

/-- The Fletcher–Reeves coefficient vanishes exactly when the current gradient
vanishes, provided the previous squared gradient is non-zero.

在前一平方梯度非零时，Fletcher–Reeves 系数恰在当前梯度为零时为零。 -/
lemma frBeta_eq_zero_iff {n : ℕ} {gprev g : Vec n} (hgprev : normSq gprev ≠ 0) :
    frBeta gprev g = 0 ↔ g = 0 := by
  unfold frBeta
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact (normSq_eq_zero_iff g).mp h
    · exact absurd h hgprev
  · intro hg
    left
    rw [hg, normSq_zero]

/-! ## The Fletcher–Reeves direction / Fletcher–Reeves 方向 -/

/-- Under the orthogonality `gᵀ dprev = 0`, the Fletcher–Reeves direction
`d = -g + β dprev` satisfies `gᵀ d = -‖g‖²`.

在正交性 `gᵀ dprev = 0` 下，Fletcher–Reeves 方向 `d = -g + β dprev` 满足
`gᵀ d = -‖g‖²`。 -/
lemma dot_frDir_eq {n : ℕ} {gprev g dprev : Vec n} (horth : dot g dprev = 0) :
    dot g (frDir gprev g dprev) = - normSq g := by
  unfold frDir normSq
  rw [dot_add_right, dot_neg_right, dot_smul_right, horth, mul_zero, add_zero]

/-- Under `gᵀ dprev = 0`, the Fletcher–Reeves direction is a non-ascent
direction: `gᵀ d ≤ 0`.

在 `gᵀ dprev = 0` 下，Fletcher–Reeves 方向是非上升方向：`gᵀ d ≤ 0`。 -/
lemma dot_frDir_nonpos {n : ℕ} {gprev g dprev : Vec n} (horth : dot g dprev = 0) :
    dot g (frDir gprev g dprev) ≤ 0 := by
  rw [dot_frDir_eq horth]
  exact neg_nonpos.mpr (normSq_nonneg g)

/-- Under `gᵀ dprev = 0`, a non-zero current gradient makes the
Fletcher–Reeves direction a strict descent direction: `gᵀ d < 0`.

在 `gᵀ dprev = 0` 下，非零当前梯度使 Fletcher–Reeves 方向成为严格下降方向：
`gᵀ d < 0`。 -/
lemma dot_frDir_neg {n : ℕ} {gprev g dprev : Vec n} (horth : dot g dprev = 0)
    (hg : g ≠ 0) : dot g (frDir gprev g dprev) < 0 := by
  rw [dot_frDir_eq horth]
  linarith [normSq_pos hg]

/-- At a stationary current gradient (`g = 0`), with a non-zero previous
squared gradient, the Fletcher–Reeves direction vanishes: `d_k = 0`.  This is
the algebraic content of the gradient termination criterion mentioned by the
card.

在当前梯度驻定（`g = 0`）且前一平方梯度非零时，Fletcher–Reeves 方向消失：
`d_k = 0`。这是理论卡提到的梯度终止判据的代数内容。 -/
lemma frDir_eq_zero_of_grad_zero {n : ℕ} {gprev dprev : Vec n} {g : Vec n}
    (hg : g = 0) (_hgprev : normSq gprev ≠ 0) : frDir gprev g dprev = 0 := by
  subst hg
  have hbeta : frBeta gprev (0 : Vec n) = 0 := by
    unfold frBeta
    rw [normSq_zero, zero_div]
  funext i
  simp [frDir, hbeta]

/-! ## Line minimization / 直线极小化 -/

/-- A line-minimizing step never increases the potential:
`U(q + α d) ≤ U(q)`.

直线极小化步长永不增大势能：`U(q + α d) ≤ U(q)`。 -/
lemma stepChoice_nonincrease {n : ℕ} {U : Vec n → ℝ} {q d : Vec n}
    (s : StepChoice U q d) : U (update q s.step d) ≤ U q := by
  have h := s.minimal 0 (le_refl (0 : ℝ))
  simpa [update] using h

/-- The line-minimizing step is the minimum of the one-dimensional energy
profile over `α ≥ 0`.

直线极小化步长是一维能量剖面在 `α ≥ 0` 上的最小值。 -/
lemma stepChoice_energyAlong_min {n : ℕ} {U : Vec n → ℝ} {q d : Vec n}
    (s : StepChoice U q d) :
    ∀ t : ℝ, 0 ≤ t → energyAlong U q d s.step ≤ energyAlong U q d t := by
  intro t ht
  simpa [energyAlong] using s.minimal t ht

/-- If some positive step along the direction strictly lowers the potential,
then the line-minimizing step is strictly positive and the configuration
actually changes.

若沿该方向存在严格降低势能的正步长，则直线极小化步长严格为正，且构型确实改变。 -/
lemma stepChoice_positive_of_improves {n : ℕ} {U : Vec n → ℝ} {q d : Vec n}
    (s : StepChoice U q d)
    (h : ∃ t : ℝ, 0 < t ∧ U (update q t d) < U q) :
    0 < s.step ∧ update q s.step d ≠ q := by
  obtain ⟨t, ht, hlt⟩ := h
  have hmin : U (update q s.step d) ≤ U (update q t d) := s.minimal t (le_of_lt ht)
  have hne : s.step ≠ 0 := by
    intro hzero
    rw [hzero] at hmin
    have hq : update q (0 : ℝ) d = q := by simp [update]
    rw [hq] at hmin
    exact (not_le_of_gt hlt) hmin
  have hpos : 0 < s.step := lt_of_le_of_ne s.nonneg (Ne.symm hne)
  refine ⟨hpos, ?_⟩
  intro heq
  rw [heq] at hmin
  exact (not_le_of_gt hlt) hmin

end FRCG
