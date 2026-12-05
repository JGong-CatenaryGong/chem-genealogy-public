/-
  ChemRelation — main comparison statements between

  * TH-000002 "Conical Intersection" (锥形交叉), card-level result
    `CI.gap_eq_zero_iff`: the two-state energy gap vanishes iff `a = d` and
    `b = 0`, and
  * TH-000032 "Kasha Rule" (Kasha 规则), card-level result
    `Kasha.LevelSystem.upperYield_eq_zero_iff`: the upper-level emission yield
    vanishes iff every level above the lowest emitting level has zero radiative
    rate,

  under the explicit formal encoding bridge `ChemRelation.GapRateBridge`.

  ## What is and is not claimed

  The two accepted theories describe different quantities in different models
  (an energy gap in a two-state Hamiltonian versus a dimensionless emission
  yield in a level-kinetics system).  There is no literal card-level map from
  `(a,b,d)` to `(rad,ic)`.  What *is* proved here is:

  * both card-level results are zero-characterizations of nonnegative
    aggregates (`ChemRelation.SharedZeroPattern`,
    `ChemRelation.ci_gap_zero_iff_square_sum`);
  * under the explicit encoding `rad 1 = CI.gap a b d` (plus `rad 0 = 1`,
    `ic = 1`), Kasha's zero-yield criterion is equivalent to the CI degeneracy
    criterion (`ChemRelation.Result`);
  * without that bridge there is no universal implication in either direction
    (`ChemRelation.no_universal_implication`).

  The encoding is a formal comparison device; no physical identification of an
  energy gap with a rate constant, and no claim about real molecules, is made.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs
import Mathlib.Tactic.NormNum

namespace ChemRelation

/-- CI 能隙为零的两个非负平方分量形式（中文）：由共享的
`nonneg_pair_zero_iff` 从 `ci_gap_zero_iff_square_sum` 得到，显示 CI 判据是“非负
分量之和为零”原则的实例。

Two nonnegative square components of the CI gap: obtained from
`ci_gap_zero_iff_square_sum` by the shared `nonneg_pair_zero_iff`, showing that the
CI criterion is an instance of the "sum of nonnegative components vanishes"
principle. -/
theorem ci_gap_zero_iff_components (a b d : ℝ) :
    CI.gap a b d = 0 ↔ (a - d) ^ 2 = 0 ∧ 4 * b ^ 2 = 0 := by
  rw [ci_gap_zero_iff_square_sum]
  exact nonneg_pair_zero_iff ((a - d) ^ 2) (4 * b ^ 2) (by positivity) (by positivity)

/-- 共享的零刻画原则（中文）：(i) 两个非负实数之和为零当且仅当二者都为零；
(ii) 有限个非负项之和为零当且仅当每一项都为零。CI 判据使用 (i) 的平方和形式，
Kasha 判据使用 (ii) 的非负发射贡献和形式。

The shared zero-characterization principle: (i) a sum of two nonnegative reals
vanishes iff both vanish; (ii) a finite sum of nonnegative terms vanishes iff
every term does.  The CI criterion uses the sum-of-squares form (i); the Kasha
criterion uses the nonnegative emission-contribution form (ii). -/
theorem SharedZeroPattern :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y = 0 ↔ x = 0 ∧ y = 0)) ∧
    (∀ {ι : Type*} [DecidableEq ι] (I : Finset ι) (f : ι → ℝ),
      (∀ i ∈ I, 0 ≤ f i) → ((∑ i ∈ I, f i) = 0 ↔ ∀ i ∈ I, f i = 0)) :=
  ⟨nonneg_pair_zero_iff, fun I f hf => nonneg_finset_sum_zero_iff I f hf⟩

/-- **主声明 `ChemRelation.Result`**（中文）：在显式形式编码桥 `B` 下，
(1) 已接受的 CI 判据成立；(2) 桥下 Kasha 高能级发射产额为零当且仅当 CI 能隙为零；
(3) 等价地当且仅当 `a=d` 且 `b=0`；(4) 桥下产额恰为能级 `1` 的发射贡献；
(5) 其闭式为 $\mathrm{gap}/(\mathrm{gap}+1)$；(6) 能级 `0` 是最低发射能级；
(7) CI 判据可写成两个非负平方分量同时为零。所有桥前提作为 `B` 的字段显式保留。

**Main declaration `ChemRelation.Result`.** Under the explicit formal encoding
bridge `B`: (1) the accepted CI criterion holds; (2) under the bridge the Kasha
upper-level emission yield vanishes iff the CI gap vanishes; (3) equivalently iff
`a = d` and `b = 0`; (4) the bridge yield is exactly the emission contribution of
level `1`; (5) its closed form is $\mathrm{gap}/(\mathrm{gap}+1)$; (6) level `0`
is the lowest emitting level; (7) the CI criterion is the simultaneous vanishing
of two nonnegative square components.  Every bridge premise is kept as an
explicit field of `B`. -/
theorem Result (a b d : ℝ) (B : GapRateBridge a b d) :
    (CI.gap a b d = 0 ↔ a = d ∧ b = 0) ∧
    (B.L.IsLowestEmitting 0) ∧
    (B.L.upperYield 0 = 0 ↔ CI.gap a b d = 0) ∧
    (B.L.upperYield 0 = 0 ↔ a = d ∧ b = 0) ∧
    (B.L.upperYield 0 = B.L.emissionContribution 1) ∧
    (B.L.upperYield 0 = CI.gap a b d / (CI.gap a b d + 1)) ∧
    (CI.gap a b d = 0 ↔ (a - d) ^ 2 = 0 ∧ 4 * b ^ 2 = 0) :=
  ⟨CI.gap_eq_zero_iff a b d,
   B.isLowestEmitting,
   B.upperYield_zero_iff_gap_zero,
   B.upperYield_zero_iff_degenerate,
   B.upperYield_eq_emissionContribution_one,
   B.upperYield_eq_gap_div,
   ci_gap_zero_iff_components a b d⟩

/-- CI 见证值（中文）：`CI.gap 1 0 0 = 1`。

CI witness value: `CI.gap 1 0 0 = 1`. -/
theorem ci_gap_one_zero_zero : CI.gap 1 0 0 = 1 := by
  rw [CI.gap_eq_sqrt]
  norm_num

/-- **桥前提的必要性 / 无普遍蕴含**（中文）：没有 `GapRateBridge` 时，两个方向都
不存在普遍蕴含。(i) Kasha 体系 `Kasha.Examples.kashaSystem` 在高能级发射产额为零的
同时，CI 参数 `(1,0,0)` 的能隙为 `1 ≠ 0`；(ii) CI 参数 `(0,0,0)` 简并时，
反 Kasha 体系 `Kasha.Examples.antiKashaSystem` 的高能级发射产额为 `1/2 ≠ 0`。因此
关系只在显式桥下成立，而不是两个理论之间的无条件蕴含。

**Bridge-premise necessity / no universal implication.** Without a
`GapRateBridge` neither direction is a universal implication. (i) The Kasha system
`Kasha.Examples.kashaSystem` has zero upper-level yield while the CI parameters
`(1,0,0)` have gap `1 ≠ 0`; (ii) at the degenerate CI parameters `(0,0,0)`, the
anti-Kasha system `Kasha.Examples.antiKashaSystem` has upper-level yield
`1/2 ≠ 0`.  The relation therefore holds only under the explicit bridge, not as an
unconditional implication between the two theories. -/
theorem no_universal_implication :
    (∃ (N : ℕ) (L : Kasha.LevelSystem N) (s : Fin N) (a b d : ℝ),
        L.IsLowestEmitting s ∧ L.upperYield s = 0 ∧ CI.gap a b d ≠ 0) ∧
    (∃ (N : ℕ) (L : Kasha.LevelSystem N) (s : Fin N) (a b d : ℝ),
        L.IsLowestEmitting s ∧ CI.gap a b d = 0 ∧ L.upperYield s ≠ 0) := by
  constructor
  · refine ⟨3, Kasha.Examples.kashaSystem, 0, 1, 0, 0,
      Kasha.Examples.kashaSystem_isLowestEmitting,
      Kasha.Examples.kashaSystem_upperYield, ?_⟩
    rw [ci_gap_one_zero_zero]
    norm_num
  · refine ⟨3, Kasha.Examples.antiKashaSystem, 0, 0, 0, 0,
      Kasha.Examples.antiKashaSystem_isLowestEmitting, ?_, ?_⟩
    · exact (CI.gap_eq_zero_iff 0 0 0).mpr ⟨rfl, rfl⟩
    · rw [Kasha.Examples.antiKashaSystem_upperYield]
      norm_num

/-! ## Concrete non-empty witnesses / 具体非空见证 -/

namespace Examples

/-- 零能隙见证桥（中文）：CI 参数 `(0,0,0)` 的规范编码桥。

Zero-gap witness bridge: the canonical encoding of the CI parameters `(0,0,0)`. -/
noncomputable def zeroBridge : GapRateBridge 0 0 0 := encodedBridge 0 0 0

/-- 单位能隙见证桥（中文）：CI 参数 `(1,0,0)` 的规范编码桥，能隙为 `1`。

Unit-gap witness bridge: the canonical encoding of the CI parameters `(1,0,0)`,
whose gap is `1`. -/
noncomputable def unitBridge : GapRateBridge 1 0 0 := encodedBridge 1 0 0

/-- 零能隙见证：CI 能隙为零且桥下 Kasha 高能级发射产额为零（中文）。

Zero-gap witness: the CI gap and the bridged Kasha upper-level yield both
vanish. -/
theorem zeroBridge_witness :
    CI.gap 0 0 0 = 0 ∧ zeroBridge.L.upperYield 0 = 0 ∧
      zeroBridge.L.IsLowestEmitting 0 := by
  refine ⟨?_, ?_, zeroBridge.isLowestEmitting⟩
  · exact (CI.gap_eq_zero_iff 0 0 0).mpr ⟨rfl, rfl⟩
  · exact (zeroBridge.upperYield_zero_iff_degenerate).mpr ⟨rfl, rfl⟩

/-- 非零能隙见证：`CI.gap 1 0 0 = 1`（中文）。

Nonzero-gap witness: `CI.gap 1 0 0 = 1`. -/
theorem unitBridge_gap : CI.gap 1 0 0 = 1 := ci_gap_one_zero_zero

/-- 非零能隙见证：桥下高能级发射产额等于 `1/2 > 0`（中文）。

Nonzero-gap witness: the bridged upper-level yield equals `1/2 > 0`. -/
theorem unitBridge_upperYield : unitBridge.L.upperYield 0 = 1 / 2 := by
  rw [unitBridge.upperYield_eq_gap_div, unitBridge_gap]
  norm_num

/-- 非零能隙见证的正性（中文）。

Positivity of the nonzero-gap witness. -/
theorem unitBridge_upperYield_pos : 0 < unitBridge.L.upperYield 0 := by
  rw [unitBridge_upperYield]
  norm_num

end Examples

end ChemRelation
