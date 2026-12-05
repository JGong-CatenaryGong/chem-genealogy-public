/-
  ChemRelation — bridge algebra for TH-000032 (Kasha Rule) versus
  TH-000038 (Stern-Volmer Quenching).

  This module discharges the algebraic and model-theoretic steps used by the
  relation theorems in `Statements.lean`:

  * `svRatio_pos`, `svRatio_eq_one_add` — the Stern–Volmer side is reused
    through its own accepted theorems (`SternVolmer.sternVolmer_ratio_eq`);
  * `quenchedContribution_mul_eq` — the core bridge identity: the Stern–Volmer
    ratio is exactly the factor by which dynamic quenching reduces the
    emission contribution (the intrinsic quantum yield) of a Kasha level;
  * `quenchedContribution_eq_div_sv`, `emittingContributionRatio_eq_sv` —
    the same identity in quotient form, and the ratio form for an emitting
    level;
  * `upperYield_zero_invariant`, `kashaBehavior_invariant` — the Kasha
    *criterion* is invariant under dynamic quenching, even though the yields
    themselves are not;
  * `upperYield_mul_eq` — under the uniform-total-decay bridge premise B4 the
    whole upper-level yield is scaled by the same Stern–Volmer factor.

  Every statement is conditional on the explicit bridge premises of
  `Definitions.lean`; none is a global assumption.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions

namespace ChemRelation

open Kasha
open SternVolmer

noncomputable section

variable {N : ℕ}

/-- Stern–Volmer 比值为正（中文）：在 `k0 > 0` 且 `kq·q ≥ 0` 时，比值
`(k0 + kq·q)/k0` 为正。

The Stern–Volmer ratio is positive when `k0 > 0` and `kq·q ≥ 0`. -/
theorem svRatio_pos (k0 kq q : ℝ) (hk0 : 0 < k0) (hq0 : 0 ≤ kq * q) :
    0 < SternVolmer.sternVolmerRatio k0 kq q := by
  unfold SternVolmer.sternVolmerRatio SternVolmer.totalDecayRate
  exact div_pos (by linarith) hk0

/-- 复用右卡片主定理（中文）：Stern–Volmer 比值满足 `I0/I = 1 + K_SV·q`。

Reusing the right card's primary theorem: the Stern–Volmer ratio satisfies
`I0/I = 1 + K_SV·q`. -/
theorem svRatio_eq_one_add (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    SternVolmer.sternVolmerRatio k0 kq q = 1 + SternVolmer.sternVolmerConstant k0 kq * q :=
  SternVolmer.sternVolmer_ratio_eq k0 kq q hk0

/-- 桥的核心恒等式（中文）：在桥前提 B1—B3 下，动态猝灭把能级 `n` 的发射贡献
（本征量子产额）恰好缩小为 Stern–Volmer 比值的倒数倍：

[
  Phi_q(n); cdot; rac{k_0 + k_q q}{k_0}; =; Phi_0(n),
qquad
k_0 = mathrm{rad}_n + mathrm{ic}_n .
]

也就是说，Stern–Volmer 比值 `I0/I` 正是同一能级的"无猝灭量子产额 ÷ 有猝灭量子产额"。
证明用 `field_simp` 清分母后由 `ring` 收尾；左侧的分母是左卡片的总衰变率
`rad_n + ic_n` 加上桥的附加通道 `kq·q`，右侧的分母正是右卡片的总衰变率
`k0 + kq q`。

The core bridge identity: under bridge premises B1–B3, dynamic quenching
reduces the emission contribution (intrinsic quantum yield) of level `n` by
exactly the Stern–Volmer factor,
[
  Phi_q(n); cdot; rac{k_0 + k_q q}{k_0}; =; Phi_0(n),
qquad k_0 = mathrm{rad}_n + mathrm{ic}_n .
]
That is, the Stern–Volmer ratio `I0/I` is precisely "unquenched quantum yield
divided by quenched quantum yield" of the same level. -/
theorem quenchedContribution_mul_eq (L : Kasha.LevelSystem N) (B : bridgePremise) (n : Fin N) :
    (quenchedSystem L B).emissionContribution n
        * SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L n) B.kq B.q
      = Kasha.LevelSystem.emissionContribution L n := by
  have hk0 : 0 < Kasha.LevelSystem.totalDecay L n := Kasha.LevelSystem.totalDecay_pos L n
  have hk0ne : Kasha.LevelSystem.totalDecay L n ≠ 0 := ne_of_gt hk0
  have hk0q : 0 < Kasha.LevelSystem.totalDecay L n + B.kq * B.q := by
    linarith [mul_nonneg B.kq_nonneg B.q_nonneg]
  have hk0qne : Kasha.LevelSystem.totalDecay L n + B.kq * B.q ≠ 0 := ne_of_gt hk0q
  rw [quenchedSystem_emissionContribution]
  unfold quenchedEmissionContribution quenchedTotalDecay
  unfold Kasha.LevelSystem.emissionContribution
  unfold SternVolmer.sternVolmerRatio SternVolmer.totalDecayRate
  field_simp [hk0ne, hk0qne]

/-- 桥核心恒等式的商形式（中文）：
[
  Phi_q(n);=; rac{Phi_0(n)}{I_0/I}.
]

The quotient form of the core bridge identity:
[
  Phi_q(n);=; rac{Phi_0(n)}{I_0/I}.
] -/
theorem quenchedContribution_eq_div_sv (L : Kasha.LevelSystem N) (B : bridgePremise) (n : Fin N) :
    quenchedEmissionContribution L B n
      = Kasha.LevelSystem.emissionContribution L n
          / SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L n) B.kq B.q := by
  have hk0 : 0 < Kasha.LevelSystem.totalDecay L n := Kasha.LevelSystem.totalDecay_pos L n
  have hSV : 0 < SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L n) B.kq B.q :=
    svRatio_pos _ _ _ hk0 B.quenchRate_nonneg
  have hSVne : SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L n) B.kq B.q ≠ 0 :=
    ne_of_gt hSV
  rw [eq_div_iff hSVne]
  rw [← quenchedSystem_emissionContribution]
  exact quenchedContribution_mul_eq L B n

/-- 桥核心恒等式的比值形式（中文）：若能级 `n` 确实发光（`rad_n ≠ 0`），则

[
  rac{Phi_0(n)}{Phi_q(n)};=;rac{k_0 + k_q q}{k_0};=; I_0/I .
]

这是左卡片的"量子产额比"与右卡片的"强度比"给出同一结果的表述。发光假设是必要的：
若 `rad_n = 0`，则两侧都是 `0/0`，在 Lean 的除零约定下退化为 `0`。

The ratio form of the core bridge identity: if level `n` really emits
(`rad_n ≠ 0`) then
[
  rac{Phi_0(n)}{Phi_q(n)};=;rac{k_0 + k_q q}{k_0};=; I_0/I .
]
This is the statement that the left card's "quantum-yield ratio" and the right
card's "intensity ratio" give the same result.  The emitting hypothesis is
necessary: for `rad_n = 0` both sides are `0/0`, which degenerates to `0`
under Lean's division convention. -/
theorem emittingContributionRatio_eq_sv (L : Kasha.LevelSystem N) (B : bridgePremise) (n : Fin N)
    (hrad : L.rad n ≠ 0) :
    Kasha.LevelSystem.emissionContribution L n / quenchedEmissionContribution L B n
      = SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L n) B.kq B.q := by
  have hk0 : 0 < Kasha.LevelSystem.totalDecay L n := Kasha.LevelSystem.totalDecay_pos L n
  have hSV : 0 < SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L n) B.kq B.q :=
    svRatio_pos _ _ _ hk0 B.quenchRate_nonneg
  have hSVne : SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L n) B.kq B.q ≠ 0 :=
    ne_of_gt hSV
  have hqec : quenchedEmissionContribution L B n
      = Kasha.LevelSystem.emissionContribution L n
          / SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L n) B.kq B.q :=
    quenchedContribution_eq_div_sv L B n
  have hle : Kasha.LevelSystem.emissionContribution L n ≠ 0 := by
    intro h0
    exact hrad ((Kasha.LevelSystem.emissionContribution_eq_zero_iff L n).mp h0)
  rw [hqec]
  field_simp [hle, hSVne]

/-- 猝灭后发射贡献为零当且仅当原发射贡献为零（中文）：动态猝灭只增加非辐射通道，
不改变辐射率，因此"该能级不发光"这一性质在猝灭前后完全一致。

The quenched emission contribution vanishes iff the original one does: dynamic
quenching only adds a non-radiative channel and leaves the radiative rates
untouched, so "this level does not emit" is unchanged by quenching. -/
theorem quenchedContribution_eq_zero_iff (L : Kasha.LevelSystem N) (B : bridgePremise) (n : Fin N) :
    quenchedEmissionContribution L B n = 0 ↔ Kasha.LevelSystem.emissionContribution L n = 0 := by
  have hrad : quenchedEmissionContribution L B n = 0 ↔ L.rad n = 0 := by
    unfold quenchedEmissionContribution quenchedTotalDecay
    constructor
    · intro h
      rcases div_eq_zero_iff.mp h with h0 | h0
      · exact h0
      · exact absurd h0 (ne_of_gt (by linarith [mul_nonneg B.kq_nonneg B.q_nonneg,
          Kasha.LevelSystem.totalDecay_pos L n]))
    · intro h
      rw [h, zero_div]
  rw [hrad, Kasha.LevelSystem.emissionContribution_eq_zero_iff L n]

/-- Kasha 判据在动态猝灭下不变（中文）：猝灭后体系满足 Kasha 行为当且仅当原体系满足。

The Kasha criterion is invariant under dynamic quenching: the quenched system
satisfies Kasha behavior iff the original one does. -/
theorem kashaBehavior_invariant (L : Kasha.LevelSystem N) (B : bridgePremise) (s : Fin N) :
    (quenchedSystem L B).KashaBehavior s ↔ Kasha.LevelSystem.KashaBehavior L s := by
  unfold Kasha.LevelSystem.KashaBehavior
  constructor
  · intro h n hn
    have h0 := h n hn
    rw [quenchedSystem_emissionContribution] at h0
    exact (quenchedContribution_eq_zero_iff L B n).mp h0
  · intro h n hn
    have h0 := h n hn
    have h1 := (quenchedContribution_eq_zero_iff L B n).mpr h0
    rw [quenchedSystem_emissionContribution]
    exact h1

/-- 高能级发射产额为零的条件在动态猝灭下不变（中文）：猝灭后体系的高能级发射产额
为零当且仅当原体系的高能级发射产额为零。这是左卡片判据的零刻画
（`upperYield = 0` ⟺ 高能级辐射率全为零）在桥下的保持性。

The vanishing condition of the upper-level emission yield is invariant under
dynamic quenching: the quenched yield vanishes iff the original one does.  This
is the invariance of the left card's zero-characterization
(`upperYield = 0` ⟺ all upper-level radiative rates vanish) under the
bridge. -/
theorem upperYield_zero_invariant (L : Kasha.LevelSystem N) (B : bridgePremise) (s : Fin N) :
    (quenchedSystem L B).upperYield s = 0 ↔ Kasha.LevelSystem.upperYield L s = 0 := by
  constructor
  · intro h
    have h' := (Kasha.LevelSystem.upperYield_eq_zero_iff_of_lt (quenchedSystem L B) s).mp h
    have h'' : ∀ n : Fin N, s < n → L.rad n = 0 := by
      intro n hn
      have hz := h' n hn
      rw [quenchedSystem_rad] at hz
      exact hz
    exact (Kasha.LevelSystem.upperYield_eq_zero_iff_of_lt L s).mpr h''
  · intro h
    have h' := (Kasha.LevelSystem.upperYield_eq_zero_iff_of_lt L s).mp h
    have h'' : ∀ n : Fin N, s < n → (quenchedSystem L B).rad n = 0 := by
      intro n hn
      have hz := h' n hn
      rw [← quenchedSystem_rad] at hz
      exact hz
    exact (Kasha.LevelSystem.upperYield_eq_zero_iff_of_lt (quenchedSystem L B) s).mpr h''

/-- 均匀总衰变率下的高能级产额缩放（中文，桥前提 B4）：若整个能级梯共享同一个
总衰变率 `k0`，则

[
  mathrm{upperYield}_q(s); cdot; rac{k_0 + k_q q}{k_0};=; mathrm{upperYield}_0(s),
]

即高能级发射产额整体被同一个 Stern–Volmer 因子缩小。

The uniform-total-decay upper-yield scaling (bridge premise B4): if the whole
ladder shares one total decay rate `k0`, then
[
  mathrm{upperYield}_q(s); cdot; rac{k_0 + k_q q}{k_0};=; mathrm{upperYield}_0(s),
]
i.e. the upper-level emission yield is reduced by the same Stern–Volmer factor. -/
theorem upperYield_mul_eq (L : Kasha.LevelSystem N) (B : bridgePremise) (s : Fin N)
    (U : uniformDecayPremise L s) :
    (quenchedSystem L B).upperYield s
        * SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L s) B.kq B.q
      = Kasha.LevelSystem.upperYield L s := by
  have hper : ∀ n ∈ Kasha.upperLevels s,
      (quenchedSystem L B).emissionContribution n
          * SternVolmer.sternVolmerRatio (Kasha.LevelSystem.totalDecay L s) B.kq B.q
        = Kasha.LevelSystem.emissionContribution L n := by
    intro n _
    have h := quenchedContribution_mul_eq L B n
    rw [U.uniform n] at h
    exact h
  unfold Kasha.LevelSystem.upperYield
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl hper

end

end ChemRelation
