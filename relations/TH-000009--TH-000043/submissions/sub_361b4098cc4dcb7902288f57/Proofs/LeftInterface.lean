/-
  ChemRelation — left interface copy / 左端接口副本.

  Source / 来源:
    theory_no   : TH-000009 (version 3)
    theory      : Marcus Theory (Marcus 反应理论)
    submission  : sub_74f1ce7fdc544f693e53995d
    repo commit : e636a2bc960f86c0aaafae0e7c6da33c32d2b975
    repo path   : theories/TH-000009/v3/submissions/sub_74f1ce7fdc544f693e53995d
    primary     : `Marcus.activationRelation`

  The declarations below are copied verbatim from the accepted artifact's
  `Definitions.lean`, `Proofs/Algebra.lean`, `Proofs.lean` and `Statements.lean`.
  Both accepted artifacts declare the module name `Theory`, so they cannot be
  imported together; relation discipline v2 section 3 permits this
  source-annotated copy. Only the local `import` lines are adjusted for the
  single-file layout; no declaration name, signature, statement or proof text
  is changed. The order preserves the accepted import graph
  `Definitions → Proofs/Algebra → Proofs → Statements`.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Order.Monotone.Basic


/-! ## Copied verbatim from `left_src/Definitions.lean` -/

/-
  Theory TH-000009 — Marcus Theory (Marcus 反应理论)
  Definitions module.

  Theory Card (statement_zh): 对具有重组能 λ>0、反应自由能 ΔG° 的两条抛物线
  自由能面，Marcus 活化自由能为
  `ΔG‡(ΔG°) = (λ+ΔG°)²/(4λ)`。因此 `ΔG‡=0` 当且仅当 `ΔG°=−λ`。该结论是
  二抛物线模型的代数活化关系，并不单独断言所有电子转移反应具有同一重组能，
  也不保证反转区在额外条件之外一定可观测。

  Theory Card (statement_en): For parabolic reactant and product free-energy
  surfaces with reorganization energy λ>0 and reaction free energy ΔG°, the
  Marcus activation free energy is `ΔG‡(ΔG°) = (λ+ΔG°)²/(4λ)`. Therefore
  `ΔG‡=0` if and only if `ΔG°=-λ`. This is the algebraic activation relation
  for the two-parabola model.

  Model fixed in this module (the card names two parabolic surfaces but does
  not spell out their curvatures or minima):
  * `reactantSurface lam x = lam * x^2` — reactant parabola with its minimum
    at the dimensionless reaction coordinate `x = 0` and curvature `2 lam`;
  * `productSurface lam dG x = lam * (x - 1)^2 + dG` — product parabola with
    the same curvature, its minimum at `x = 1`, and vertical offset `dG`
    equal to the reaction free energy;
  * `crossingPoint lam dG = (lam + dG) / (2 lam)` — the unique intersection
    `x‡` of the two parabolas;
  * `activationGap lam dG` — the reactant-surface height at `x‡` measured
    from the reactant minimum `x = 0`;
  * `activationFreeEnergy lam dG` — the same barrier written as
    `lam * (x‡)^2`, i.e. the Marcus activation free energy `ΔG‡`;
  * `barrier lam dG = (lam + dG)^2 / (4 lam)` — the closed Marcus form.

  Units and conventions: all free energies (`lam`, `dG`, and every returned
  barrier) are molar free energies in J·mol⁻¹; the reaction coordinate `x`
  is dimensionless. `lam` is strictly positive in every main result and is
  supplied as an explicit hypothesis `0 < lam`; it is not a hidden
  typeclass assumption. The sign convention is ΔG° = G°(product) −
  G°(reactant). Following the card's description, the reaction free energy
  ΔG° itself is the driving-force variable: the barrierless point is
  ΔG° = −λ (a driving force equal to minus the reorganization energy), and
  the inverted region is ΔG° < −λ (an even more negative, i.e. stronger,
  driving force). Lean works with real numbers and performs no unit
  conversion.
  These definitions introduce no physical premise beyond fixing the
  symmetric one-dimensional two-parabola model named by the card; the
  additional model assumptions are recorded in `report.json`
  (`premise_gaps`).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  Only `Mathlib.Basic.Real.Basic` is imported here; tactics are imported by
  the proof modules. The umbrella `Mathlib` module is deliberately avoided.
-/

namespace Marcus

/-- 反应物自由能面（抛物线）：`G_R(x) = λ x²`，最小值在无量纲反应坐标 `x = 0`，
曲率为 `2λ`。`lam` 是重组能 λ（J·mol⁻¹），`x` 是无量纲反应坐标。

Reactant free-energy surface (parabola): `G_R(x) = λ x²`, with its minimum
at the dimensionless reaction coordinate `x = 0` and curvature `2λ`. `lam`
is the reorganization energy λ (J·mol⁻¹) and `x` is dimensionless. -/
noncomputable def reactantSurface (lam x : ℝ) : ℝ := lam * x ^ 2

/-- 产物自由能面（抛物线）：`G_P(x) = λ (x−1)² + ΔG°`，与反应物面同曲率，
最小值在 `x = 1`，竖直偏移为反应自由能 ΔG°（J·mol⁻¹）。`dG` 采用
ΔG° = G°(产物) − G°(反应物) 的符号约定。

Product free-energy surface (parabola): `G_P(x) = λ (x−1)² + ΔG°`, with the
same curvature as the reactant surface, its minimum at `x = 1`, and vertical
offset equal to the reaction free energy ΔG° (J·mol⁻¹). `dG` uses the sign
convention ΔG° = G°(product) − G°(reactant). -/
noncomputable def productSurface (lam dG x : ℝ) : ℝ := lam * (x - 1) ^ 2 + dG

/-- 两条抛物线的唯一交点（过渡态反应坐标）：
`x‡ = (λ + ΔG°) / (2λ)`。要求 `λ ≠ 0`；主结果中使用 `0 < λ`。

The unique intersection (transition-state reaction coordinate) of the two
parabolas: `x‡ = (λ + ΔG°) / (2λ)`. Requires `λ ≠ 0`; the main results use
the stronger hypothesis `0 < λ`. -/
noncomputable def crossingPoint (lam dG : ℝ) : ℝ := (lam + dG) / (2 * lam)

/-- 从反应物最小值 `x = 0` 量起的交点处反应物面高度：
`activationGap = G_R(x‡) − G_R(0)`。这是二抛物线模型给出的活化自由能。

The reactant-surface height at the crossing measured from the reactant
minimum `x = 0`: `activationGap = G_R(x‡) − G_R(0)`. This is the activation
free energy supplied by the two-parabola model. -/
noncomputable def activationGap (lam dG : ℝ) : ℝ :=
  reactantSurface lam (crossingPoint lam dG) - reactantSurface lam 0

/-- Marcus 活化自由能 `ΔG‡`，按交点高度写为 `λ (x‡)²`（J·mol⁻¹）。它与闭式
`(λ+ΔG°)²/(4λ)` 的相等性是定理 `activationFreeEnergy_eq_formula`。

The Marcus activation free energy `ΔG‡`, written as the crossing height
`λ (x‡)²` (J·mol⁻¹). Its equality with the closed form `(λ+ΔG°)²/(4λ)` is
the theorem `activationFreeEnergy_eq_formula`. -/
noncomputable def activationFreeEnergy (lam dG : ℝ) : ℝ :=
  lam * crossingPoint lam dG ^ 2

/-- Marcus 活化自由能的闭式：`ΔG‡ = (λ + ΔG°)² / (4λ)`（J·mol⁻¹）。
定义域为 `λ ≠ 0`；每个主结果都显式假设 `0 < λ`。

Closed Marcus form of the activation free energy:
`ΔG‡ = (λ + ΔG°)² / (4λ)` (J·mol⁻¹). The expression is defined for
`λ ≠ 0`; every main result explicitly assumes `0 < λ`. -/
noncomputable def barrier (lam dG : ℝ) : ℝ := (lam + dG) ^ 2 / (4 * lam)

end Marcus


/-! ## Copied verbatim from `left_src/Proofs/Algebra.lean` -/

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


/-! ## Copied verbatim from `left_src/Proofs.lean` -/

/-
  Theory TH-000009 — Marcus Theory (Marcus 反应理论)
  Proof aggregator and card-level corollaries.

  `Proofs.Algebra` contains the real algebra of the two-parabola model.
  This module exposes it as the single `Proofs` import used by
  `Statements`, and adds the card-level statements about the barrierless
  point and the inverted region.

  No new physical premise is introduced here. `barrier_pos_iff` is the
  positive-barrier form of the barrierless criterion; `invertedRegion` is
  the monotonicity corollary of the Marcus quadratic in the inverted
  region; `normalRegion` is the complementary statement below the
  reorganization-energy threshold. Following the card, ΔG° itself is the
  driving-force variable, so the barrierless point is ΔG°=−λ and the
  inverted region is ΔG°<−λ.
-/

namespace Marcus

/-- 正活化垒判据（中文）：当 `λ > 0` 时，`0 < ΔG‡ ↔ ΔG° ≠ −λ`。
这是无垒点判据的正值形式。

Positive-barrier criterion: for `λ > 0`, `0 < ΔG‡ ↔ ΔG° ≠ −λ`. This is
the positive form of the barrierless criterion. -/
theorem barrier_pos_iff {lam : ℝ} (hlam : 0 < lam) (dG : ℝ) :
    0 < barrier lam dG ↔ dG ≠ -lam := by
  constructor
  · intro h hz
    rw [hz, barrier_at_neg_lambda hlam] at h
    exact lt_irrefl 0 h
  · intro hne
    unfold barrier
    have hne' : lam + dG ≠ 0 := by
      intro h
      exact hne (by linarith)
    exact div_pos (sq_pos_of_ne_zero hne') (by positivity)

/-- 正常区（中文）：当 `λ > 0` 且 `−λ ≤ ΔG°₁ < ΔG°₂` 时，
`ΔG‡(ΔG°₁) < ΔG‡(ΔG°₂)`。按卡片的用法把 ΔG° 本身视为驱动力：在
ΔG° > −λ 时，驱动力越强（ΔG° 越负）活化自由能越低。

Normal region: for `λ > 0` and `−λ ≤ ΔG°₁ < ΔG°₂`,
`ΔG‡(ΔG°₁) < ΔG‡(ΔG°₂)`. Following the card, ΔG° itself is the
driving-force variable: for ΔG° > −λ, a stronger driving force (a more
negative ΔG°) gives a lower activation free energy. -/
theorem normalRegion {lam dG₁ dG₂ : ℝ} (hlam : 0 < lam)
    (h₁ : -lam ≤ dG₁) (h₂ : dG₁ < dG₂) :
    barrier lam dG₁ < barrier lam dG₂ := by
  exact barrier_strictMonoOn (lam := lam) hlam
    (Set.mem_Ici.mpr h₁) (Set.mem_Ici.mpr (by linarith)) h₂

/-- 反转区（中文）：当 `λ > 0` 且 `ΔG°₁ < ΔG°₂ ≤ −λ` 时，
`ΔG‡(ΔG°₂) < ΔG‡(ΔG°₁)`。按卡片的用法把 ΔG° 本身视为驱动力：超过
−λ 后，驱动力越强（ΔG° 越负）活化自由能反而越大。

Inverted region: for `λ > 0` and `ΔG°₁ < ΔG°₂ ≤ −λ`,
`ΔG‡(ΔG°₂) < ΔG‡(ΔG°₁)`. Following the card, ΔG° itself is the
driving-force variable: beyond −λ, a stronger driving force (a more
negative ΔG°) gives a larger activation free energy. -/
theorem invertedRegion {lam dG₁ dG₂ : ℝ} (hlam : 0 < lam)
    (h₁ : dG₁ < dG₂) (h₂ : dG₂ ≤ -lam) :
    barrier lam dG₂ < barrier lam dG₁ := by
  have hmem₁ : dG₁ ∈ Set.Iic (-lam) := Set.mem_Iic.mpr (by linarith)
  have hmem₂ : dG₂ ∈ Set.Iic (-lam) := Set.mem_Iic.mpr h₂
  exact barrier_strictAntiOn hlam hmem₁ hmem₂ h₁

end Marcus


/-! ## Copied verbatim from `left_src/Statements.lean` -/

/-
  Theory TH-000009 — Marcus Theory (Marcus 反应理论)
  Statements module: the results claimed by the Theory Card.

  Theory Card (statement_zh): 对具有重组能 λ>0、反应自由能 ΔG° 的两条抛物线
  自由能面，Marcus 活化自由能为 `ΔG‡(ΔG°)=(λ+ΔG°)²/(4λ)`。因此 `ΔG‡=0`
  当且仅当 `ΔG°=−λ`。该结论是二抛物线模型的代数活化关系，并不单独断言所有
  电子转移反应具有同一重组能，也不保证反转区在额外条件之外一定可观测。

  Theory Card (statement_en): For parabolic reactant and product free-energy
  surfaces with reorganization energy λ>0 and reaction free energy ΔG°, the
  Marcus activation free energy is `ΔG‡(ΔG°)=(λ+ΔG°)²/(4λ)`. Therefore
  `ΔG‡=0` if and only if `ΔG°=-λ`. This is the algebraic activation relation
  for the two-parabola model; it does not by itself assert that every
  electron-transfer reaction follows the same reorganization energy or that
  the inverted region is observable without additional assumptions.

  Results:
  * `activationRelation` — primary result: `x‡ = (λ+ΔG°)/(2λ)` is a common
    point of the two parabolas, `ΔG‡ = (λ+ΔG°)²/(4λ)`, and `ΔG‡ = 0` iff
    `ΔG° = −λ`;
  * `activationFreeEnergy_eq_formula` (in `Proofs.Algebra`) — the Marcus
    formula;
  * `activationFreeEnergy_eq_zero_iff` (in `Proofs.Algebra`) — the
    barrierless-point criterion;
  * `invertedRegion`, `normalRegion` (in `Proofs`) — the monotonicity on
    either side of the barrierless point;
  * concrete non-triviality witnesses in `Marcus.Examples`.

  The card explicitly does not claim that all electron-transfer reactions
  share the same reorganization energy, nor that the inverted region is
  observable. Those boundaries are reported in `report.json`
  (`premise_gaps`, `limitations`) and are not encoded as hypotheses of the
  algebraic results. No physical bridge premise is introduced.
-/

namespace Marcus

/-- 主定理（中文）：设重组能 `λ > 0`，反应自由能 `ΔG°` 任意。则
`x‡ = (λ+ΔG°)/(2λ)` 是两条抛物线自由能面的公共点；
Marcus 活化自由能满足 `ΔG‡ = (λ+ΔG°)²/(4λ)`；并且
`ΔG‡ = 0 ↔ ΔG° = −λ`。这把卡片中的两抛物线模型、活化自由能公式与
无垒点判据合并为一个关系相关的定理。

Primary theorem: let the reorganization energy satisfy `λ > 0` and let the
reaction free energy `ΔG°` be arbitrary. Then `x‡ = (λ+ΔG°)/(2λ)` is a
common point of the two parabolic free-energy surfaces; the Marcus
activation free energy satisfies `ΔG‡ = (λ+ΔG°)²/(4λ)`; and
`ΔG‡ = 0 ↔ ΔG° = −λ`. This packages the card's two-parabola model, the
activation-free-energy formula, and the barrierless criterion into one
relation-relevant theorem. -/
theorem activationRelation {lam dG : ℝ} (hlam : 0 < lam) :
    reactantSurface lam (crossingPoint lam dG) =
        productSurface lam dG (crossingPoint lam dG) ∧
      activationFreeEnergy lam dG = (lam + dG) ^ 2 / (4 * lam) ∧
      (activationFreeEnergy lam dG = 0 ↔ dG = -lam) := by
  refine ⟨?_, ?_, ?_⟩
  · exact crossingPoint_intersection (ne_of_gt hlam)
  · exact activationFreeEnergy_eq_formula (ne_of_gt hlam)
  · exact activationFreeEnergy_eq_zero_iff hlam

namespace Examples

/-! ## Concrete non-triviality witnesses -/

/-- 中文：取 `λ = 4`、`ΔG° = −8`，交点 `x‡ = −1/2` 位于两条抛物线上，
交点处反应物面高度为 `1`。

English: for `λ = 4` and `ΔG° = −8`, the crossing `x‡ = −1/2` lies on both
parabolas with reactant-surface height `1`. -/
theorem example_intersection_four_neg_eight :
    reactantSurface 4 (crossingPoint 4 (-8)) =
      productSurface 4 (-8) (crossingPoint 4 (-8)) := by
  norm_num [reactantSurface, productSurface, crossingPoint]

/-- 中文：同一实例的交点高度值为 `1`。

English: the crossing height for the same instance is `1`. -/
theorem example_intersection_value :
    reactantSurface 4 (crossingPoint 4 (-8)) = 1 := by
  norm_num [reactantSurface, crossingPoint]

/-- 中文：`λ = 4`、`ΔG° = −1` 时 `ΔG‡ = 9/16`，是一个非零非平凡值。

English: for `λ = 4` and `ΔG° = −1`, `ΔG‡ = 9/16`, a nontrivial nonzero
value. -/
theorem example_barrier_four_neg_one : barrier 4 (-1) = 9 / 16 := by
  norm_num [barrier]

/-- 中文：`λ = 4`、`ΔG° = −8` 时 `ΔG‡ = 1`，与 `ΔG° = −1` 的值不同，
说明结果确实依赖反应自由能。

English: for `λ = 4` and `ΔG° = −8`, `ΔG‡ = 1`, different from the value at
`ΔG° = −1`, witnessing genuine dependence on the reaction free energy. -/
theorem example_barrier_four_neg_eight : barrier 4 (-8) = 1 := by
  norm_num [barrier]

/-- 中文：`λ = 4`、`ΔG° = −4` 时 `ΔG‡ = 0`，即无垒点。

English: for `λ = 4` and `ΔG° = −4`, `ΔG‡ = 0`, the barrierless point. -/
theorem example_barrier_four_neg_four : barrier 4 (-4) = 0 := by
  norm_num [barrier]

/-- 中文：零驱动力处 `ΔG‡ = λ/4`；取 `λ = 1` 得 `1/4`。

English: at zero driving force `ΔG‡ = λ/4`; for `λ = 1` this is `1/4`. -/
theorem example_barrier_one_zero : barrier 1 0 = 1 / 4 := by
  norm_num [barrier]

/-- 中文：反转区实例：`ΔG° = −8` 比 `ΔG° = −1` 驱动力更强，但
`ΔG‡(−8) = 1 > 9/16 = ΔG‡(−1)`。

English: inverted-region instance: `ΔG° = −8` is a stronger driving force
than `ΔG° = −1`, yet `ΔG‡(−8) = 1 > 9/16 = ΔG‡(−1)`. -/
theorem example_barrier_strictAnti : barrier 4 (-8) > barrier 4 (-1) := by
  norm_num [barrier]

/-- 中文：`ΔG° = −1` 不是无垒点：`barrier 4 (−1) ≠ 0`，
说明无垒条件不是普遍成立的。

English: `ΔG° = −1` is not the barrierless point: `barrier 4 (−1) ≠ 0`, so
the barrierless condition is not automatic. -/
theorem example_barrier_ne_zero : barrier 4 (-1) ≠ 0 := by
  norm_num [barrier]

/-- 中文：主定理在 `λ = 4`、`ΔG° = −4` 上的实例：活化自由能为零，
且无垒点判据给出 `−4 = −4`。这证明主定理的前提可满足、结论非空。

English: instance of the primary theorem at `λ = 4`, `ΔG° = −4`: the
activation free energy vanishes and the barrierless criterion yields
`−4 = −4`. This witnesses that the primary theorem has satisfiable
hypotheses and a nonvacuous conclusion. -/
theorem example_primary_instance :
    activationFreeEnergy 4 (-4) = 0 ∧
      (activationFreeEnergy 4 (-4) = 0 ↔ (-4 : ℝ) = -(4 : ℝ)) := by
  have h := activationRelation (lam := 4) (dG := -4) (by norm_num)
  exact ⟨h.2.2.mpr rfl, h.2.2⟩

end Examples

end Marcus

