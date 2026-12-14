/-
  Weak Monoprotic Acid Speciation and Buffer Capacity (TH-000206)
  — speciation proofs / 物种分布证明模块.

  【中文】本模块证明弱一元酸的物种分布：
  * 由 `C_a = [HA] + [A⁻]` 与 `K_a = h[A⁻]/[HA]` 唯一解出
    `[A⁻] = C_a K_a/(K_a+h)`、`[HA] = C_a h/(K_a+h)`；
  * 这两个表达式满足质量守恒与平衡关系；
  * 在 `h = K_a` 时两者都等于 `C_a/2`。

  证明只使用实数代数；正浓度假设用于保证分母非零并使物理解释成立。

  【English】This module proves the speciation of a weak monoprotic acid:
  * from `C_a = [HA] + [A⁻]` and `K_a = h[A⁻]/[HA]`, the unique solution is
    `[A⁻] = C_a K_a/(K_a+h)` and `[HA] = C_a h/(K_a+h)`;
  * these expressions satisfy mass conservation and the equilibrium
    relation;
  * at `h = K_a` both equal `C_a/2`.

  The proofs use only real algebra; strict positivity is used to ensure
  nonvanishing denominators and the physical reading.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom,
  `native_decide` or `unsafe`.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BUFFER

noncomputable section

/-- 【中文】水的自偶电离关系：当 `h ≠ 0` 时
`h [OH⁻] = K_w`。由 `[OH⁻] = K_w/h` 直接得到。

[English] The water autoionisation relation: when `h ≠ 0`,
`h [OH⁻] = K_w`. This follows directly from `[OH⁻] = K_w/h`. -/
theorem hydroxideConc_relation (Kw h : ℝ) (hh : h ≠ 0) :
    h * hydroxideConc Kw h = Kw := by
  unfold hydroxideConc
  field_simp [hh]

/-- 【中文】物种分布满足质量守恒：
`[A⁻] + [HA] = C_a`（当 `K_a + h ≠ 0`）。

[English] The speciation satisfies mass conservation:
`[A⁻] + [HA] = C_a` (when `K_a + h ≠ 0`). -/
theorem anionConc_add_acidConc (Ca Ka h : ℝ) (hden : Ka + h ≠ 0) :
    anionConc Ca Ka h + acidConc Ca Ka h = Ca := by
  unfold anionConc acidConc
  field_simp [hden]

/-- 【中文】物种分布的平衡关系：
`K_a [HA] = h [A⁻]`。这正是 `K_a = h[A⁻]/[HA]` 在 `[HA] ≠ 0` 时的
等价形式。

[English] The equilibrium relation for the speciation:
`K_a [HA] = h [A⁻]`. This is the equivalent form of
`K_a = h[A⁻]/[HA]` when `[HA] ≠ 0`. -/
theorem equilibrium_relation (Ca Ka h : ℝ) :
    Ka * acidConc Ca Ka h = h * anionConc Ca Ka h := by
  unfold acidConc anionConc
  ring

/-- 【中文】物种分布的平衡常数比：
在正浓度下 `K_a = h [A⁻]/[HA]` 对上述分布表达式成立。

[English] The equilibrium-constant ratio for the speciation: at positive
concentrations, `K_a = h [A⁻]/[HA]` holds for the displayed expressions. -/
theorem speciation_ratio {Ca Ka h : ℝ}
    (hCa : 0 < Ca) (hKa : 0 < Ka) (hh : 0 < h) :
    Ka = h * anionConc Ca Ka h / acidConc Ca Ka h := by
  have hden : Ka + h ≠ 0 := by positivity
  have hCa_ne : Ca ≠ 0 := ne_of_gt hCa
  have hh_ne : h ≠ 0 := ne_of_gt hh
  unfold anionConc acidConc
  field_simp [hden, hCa_ne, hh_ne]

/-- 【中文】物种分布的唯一性：若 `HA, A` 满足质量守恒
`C_a = HA + A` 与平衡关系 `K_a = h A / HA`，且 `HA ≠ 0`、`K_a + h ≠ 0`，
则 `A = C_a K_a/(K_a+h)` 且 `HA = C_a h/(K_a+h)`。

[English] Uniqueness of speciation: if `HA, A` satisfy mass conservation
`C_a = HA + A` and the equilibrium relation `K_a = h A / HA`, with
`HA ≠ 0` and `K_a + h ≠ 0`, then `A = C_a K_a/(K_a+h)` and
`HA = C_a h/(K_a+h)`. -/
theorem speciation_unique_aux {Ca Ka h HA A : ℝ}
    (hh : 0 < h) (hKa : 0 < Ka) (hHA : 0 < HA) (hA : 0 < A)
    (hmass : Ca = HA + A) (heq : Ka = h * A / HA) :
    A = anionConc Ca Ka h ∧ HA = acidConc Ca Ka h := by
  have hHA_ne : HA ≠ 0 := ne_of_gt hHA
  have hden : Ka + h ≠ 0 := by positivity
  have hCa_pos : 0 < Ca := by linarith
  have hlin : Ka * HA = h * A := by
    field_simp [hHA_ne] at heq
    linarith [heq]
  constructor
  · unfold anionConc
    field_simp [hden]
    nlinarith [hmass, hlin]
  · unfold acidConc
    field_simp [hden]
    nlinarith [hmass, hlin]

/-- 【中文】物种分布的两个表达式同时满足质量守恒与平衡关系。

[English] The two speciation expressions satisfy mass conservation and the
equilibrium relation simultaneously. -/
theorem speciation_satisfies (Ca Ka h : ℝ) (hden : Ka + h ≠ 0) :
    anionConc Ca Ka h + acidConc Ca Ka h = Ca ∧
      Ka * acidConc Ca Ka h = h * anionConc Ca Ka h :=
  ⟨anionConc_add_acidConc Ca Ka h hden, equilibrium_relation Ca Ka h⟩

/-- 【中文】在 `h = K_a` 处两种形式的浓度相等，均为 `C_a/2`。

[English] At `h = K_a` the two forms have equal concentration, both
`C_a/2`. -/
theorem speciation_half_at_pKa {Ca Ka : ℝ} (hCa : 0 < Ca) (hKa : 0 < Ka) :
    anionConc Ca Ka Ka = Ca / 2 ∧ acidConc Ca Ka Ka = Ca / 2 := by
  have hKa_ne : Ka ≠ 0 := ne_of_gt hKa
  constructor
  · unfold anionConc
    field_simp [hKa_ne]
    ring
  · unfold acidConc
    field_simp [hKa_ne]
    ring

end

end BUFFER
