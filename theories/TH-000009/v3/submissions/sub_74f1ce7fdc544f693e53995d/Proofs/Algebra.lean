/-
  Theory TH-000009 — Marcus Theory (Marcus 反应理论)
  Algebraic proof module.

  This module contains the real algebra of the symmetric one-dimensional
  two-parabola model fixed in `Definitions.lean`:

  * `crossingPoint_intersection` — `x‡ = (λ+ΔG°)/(2λ)` lies on both
    parabolas;
  * `crossingPoint_unique` — for `λ ≠ 0` it is the only intersection;
  * `activationFreeEnergy_eq_formula` — the crossing height equals
    `(λ+ΔG°)²/(4λ)`;
  * `barrier_eq_zero_iff` / `activationFreeEnergy_eq_zero_iff` — the barrier
    vanishes exactly at `ΔG° = −λ`;
  * `barrier_nonneg` / `barrier_min` — the barrier is nonnegative and is
    minimized at the barrierless point;
  * `barrier_strictAntiOn` / `barrier_strictMonoOn` — the barrier strictly
    decreases for `ΔG° ≤ −λ` and strictly increases for `ΔG° ≥ −λ`.

  Here ΔG° itself is the card's driving-force variable: ΔG° = −λ is the
  barrierless driving force, and ΔG° < −λ is the inverted region.

  Every statement is a theorem about real numbers with the explicit
  hypothesis `0 < λ` (or the weaker `λ ≠ 0` where positivity is not needed).
  No physical premise and no custom axiomatic declaration is introduced. The card's
  additional modelling assumptions and scope boundaries are recorded in
  `report.json` (`premise_gaps`, `limitations`).
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Order.Monotone.Basic

namespace Marcus

/-! ## The intersection of the two parabolas -/

/-- 交点恒等式（中文）：当 `λ ≠ 0` 时，`x‡ = (λ+ΔG°)/(2λ)` 同时位于反应物面
与产物面上，即 `G_R(x‡) = G_P(x‡)`。

Intersection identity: for `λ ≠ 0`, `x‡ = (λ+ΔG°)/(2λ)` lies on both
surfaces, i.e. `G_R(x‡) = G_P(x‡)`. -/
theorem crossingPoint_intersection {lam dG : ℝ} (hlam : lam ≠ 0) :
    reactantSurface lam (crossingPoint lam dG) =
      productSurface lam dG (crossingPoint lam dG) := by
  unfold reactantSurface productSurface crossingPoint
  field_simp
  ring

/-- 交点唯一性（中文）：当 `λ ≠ 0` 时，两条抛物线的任意公共点都等于
`(λ+ΔG°)/(2λ)`。

Uniqueness of the intersection: for `λ ≠ 0`, every common point of the two
parabolas equals `(λ+ΔG°)/(2λ)`. -/
theorem crossingPoint_unique {lam dG x : ℝ} (hlam : lam ≠ 0)
    (h : reactantSurface lam x = productSurface lam dG x) :
    x = crossingPoint lam dG := by
  unfold reactantSurface productSurface at h
  have h2 : 2 * lam * x = lam + dG := by nlinarith [h]
  unfold crossingPoint
  field_simp
  linarith

/-! ## The Marcus activation free energy -/

/-- 从反应物最小值量起的交点高度等于 `λ (x‡)²`（中文）。

The crossing height measured from the reactant minimum equals `λ (x‡)²`. -/
theorem activationGap_eq_activationFreeEnergy (lam dG : ℝ) :
    activationGap lam dG = activationFreeEnergy lam dG := by
  unfold activationGap activationFreeEnergy reactantSurface
  ring

/-- Marcus 公式（中文）：当 `λ ≠ 0` 时，
`ΔG‡ = (λ+ΔG°)²/(4λ)`。证明只用实代数，不引入额外物理前提。

Marcus formula: for `λ ≠ 0`,
`ΔG‡ = (λ+ΔG°)²/(4λ)`. The proof is purely real algebra and introduces no
additional physical premise. -/
theorem activationFreeEnergy_eq_formula {lam dG : ℝ} (hlam : lam ≠ 0) :
    activationFreeEnergy lam dG = (lam + dG) ^ 2 / (4 * lam) := by
  unfold activationFreeEnergy crossingPoint
  field_simp
  ring

/-- 几何定义的活化自由能与闭式 `barrier` 相等（中文）。

The geometrically defined activation free energy equals the closed form
`barrier`. -/
theorem activationFreeEnergy_eq_barrier {lam dG : ℝ} (hlam : lam ≠ 0) :
    activationFreeEnergy lam dG = barrier lam dG := by
  rw [activationFreeEnergy_eq_formula hlam]
  rfl

/-- 活化自由能非负（中文）：当 `λ > 0` 时，`0 ≤ ΔG‡`。

Nonnegativity: for `λ > 0`, `0 ≤ ΔG‡`. -/
theorem barrier_nonneg {lam : ℝ} (hlam : 0 < lam) (dG : ℝ) :
    0 ≤ barrier lam dG := by
  unfold barrier
  positivity

/-- 无垒点判据（中文）：当 `λ > 0` 时，`ΔG‡ = 0 ↔ ΔG° = −λ`。

Barrierless criterion: for `λ > 0`, `ΔG‡ = 0 ↔ ΔG° = −λ`. -/
theorem barrier_eq_zero_iff {lam : ℝ} (hlam : 0 < lam) (dG : ℝ) :
    barrier lam dG = 0 ↔ dG = -lam := by
  unfold barrier
  constructor
  · intro h
    have h4 : (4 * lam) ≠ 0 := by positivity
    rw [div_eq_zero_iff] at h
    rcases h with h | h
    · have hsq : (lam + dG) ^ 2 = 0 := h
      have hzero : lam + dG = 0 := by
        exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq
      linarith
    · exact absurd h h4
  · intro h
    rw [h]
    ring

/-- 几何定义的活化自由能的无垒点判据（中文）：当 `λ > 0` 时，
`ΔG‡ = 0 ↔ ΔG° = −λ`。

Barrierless criterion for the activation free energy: for `λ > 0`,
`ΔG‡ = 0 ↔ ΔG° = −λ`. -/
theorem activationFreeEnergy_eq_zero_iff {lam dG : ℝ} (hlam : 0 < lam) :
    activationFreeEnergy lam dG = 0 ↔ dG = -lam := by
  rw [activationFreeEnergy_eq_formula (ne_of_gt hlam)]
  exact barrier_eq_zero_iff hlam dG

/-- 活化自由能非负（中文），以几何定义表述。

Nonnegativity of the activation free energy in its geometric definition. -/
theorem activationFreeEnergy_nonneg {lam : ℝ} (hlam : 0 < lam) (dG : ℝ) :
    0 ≤ activationFreeEnergy lam dG := by
  rw [activationFreeEnergy_eq_barrier (ne_of_gt hlam)]
  exact barrier_nonneg hlam dG

/-- 在无垒点处活化自由能为零（中文）。

The activation free energy vanishes at the barrierless point. -/
theorem barrier_at_neg_lambda {lam : ℝ} (hlam : 0 < lam) :
    barrier lam (-lam) = 0 :=
  (barrier_eq_zero_iff hlam (-lam)).mpr rfl

/-- 零驱动力（`ΔG° = 0`）处的 Marcus 活化自由能为 `λ/4`（中文）。

At zero reaction free energy (`ΔG° = 0`) the Marcus activation free energy
is `λ/4`. -/
theorem barrier_at_zero {lam : ℝ} (hlam : lam ≠ 0) :
    barrier lam 0 = lam / 4 := by
  unfold barrier
  field_simp
  ring

/-- 关于无垒点的对称性（中文）：
`ΔG‡(−λ+δ) = ΔG‡(−λ−δ)`。

Symmetry about the barrierless point:
`ΔG‡(−λ+δ) = ΔG‡(−λ−δ)`. -/
theorem barrier_symmetric {lam : ℝ} (hlam : lam ≠ 0) (δ : ℝ) :
    barrier lam (-lam + δ) = barrier lam (-lam - δ) := by
  unfold barrier
  field_simp
  ring

/-- 无垒点是全局最小值（中文）：当 `λ > 0` 时，
`ΔG‡(−λ) ≤ ΔG‡(ΔG°)` 对一切 `ΔG°` 成立。

The barrierless point is a global minimum: for `λ > 0`,
`ΔG‡(−λ) ≤ ΔG‡(ΔG°)` for every `ΔG°`. -/
theorem barrier_min {lam : ℝ} (hlam : 0 < lam) (dG : ℝ) :
    barrier lam (-lam) ≤ barrier lam dG := by
  rw [barrier_at_neg_lambda hlam]
  exact barrier_nonneg hlam dG

/-! ## Normal and inverted regions -/

/-- 正常区单调性（中文）：当 `λ > 0` 时，`ΔG‡` 在 `ΔG° ≥ −λ` 上严格递增；
即驱动力未超过重组能时，增大驱动力降低活化自由能。

Normal-region monotonicity: for `λ > 0`, `ΔG‡` is strictly increasing on
`ΔG° ≥ −λ`; below the reorganization-energy threshold, a larger driving
force lowers the activation free energy. -/
theorem barrier_strictMonoOn {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (barrier lam) (Set.Ici (-lam)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  unfold barrier
  have h4 : 0 < 4 * lam := by linarith
  rw [div_lt_div_iff_of_pos_right h4]
  have ha : 0 ≤ lam + x := by linarith
  have hb : 0 < lam + y := by linarith
  rw [sq_lt_sq, abs_of_nonneg ha, abs_of_pos hb]
  linarith

/-- 反转区单调性（中文）：当 `λ > 0` 时，`ΔG‡` 在 `ΔG° ≤ −λ` 上严格递减；
即驱动力超过重组能后，继续增大驱动力反而增大活化自由能。

Inverted-region monotonicity: for `λ > 0`, `ΔG‡` is strictly decreasing on
`ΔG° ≤ −λ`; beyond the reorganization-energy threshold, a larger driving
force increases the activation free energy. -/
theorem barrier_strictAntiOn {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (barrier lam) (Set.Iic (-lam)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Iic] at hx hy
  unfold barrier
  have h4 : 0 < 4 * lam := by linarith
  rw [div_lt_div_iff_of_pos_right h4]
  have ha : lam + x < 0 := by linarith
  have hb : lam + y ≤ 0 := by linarith
  rw [sq_lt_sq, abs_of_neg ha, abs_of_nonpos hb]
  linarith

/-- 几何定义的活化自由能在正常区严格递增（中文）。

The geometric activation free energy is strictly increasing in the normal
region. -/
theorem activationFreeEnergy_strictMonoOn {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (activationFreeEnergy lam) (Set.Ici (-lam)) := by
  have hfun : activationFreeEnergy lam = barrier lam := by
    funext dG
    exact activationFreeEnergy_eq_barrier (ne_of_gt hlam)
  simpa [hfun] using barrier_strictMonoOn (lam := lam) hlam

/-- 几何定义的活化自由能在反转区严格递减（中文）。

The geometric activation free energy is strictly decreasing in the
inverted region. -/
theorem activationFreeEnergy_strictAntiOn {lam : ℝ} (hlam : 0 < lam) :
    StrictAntiOn (activationFreeEnergy lam) (Set.Iic (-lam)) := by
  have hfun : activationFreeEnergy lam = barrier lam := by
    funext dG
    exact activationFreeEnergy_eq_barrier (ne_of_gt hlam)
  simpa [hfun] using barrier_strictAntiOn (lam := lam) hlam

end Marcus
