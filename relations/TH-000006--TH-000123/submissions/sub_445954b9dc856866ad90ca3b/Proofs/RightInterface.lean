/-
  Interface copy of the accepted right theory TH-000123 v3
  "Boltzmann–Gibbs Statistical Entropy" (submission sub_f0d5d712475f76165e1a039c,
  repo commit 80c1499364dacf4f13efe8df2165a46027fbe992).

  Declaration names and signatures are copied verbatim from the accepted
  artifact.  Only the module imports are consolidated: the accepted files
  `Definitions.lean`, `Proofs.lean` and `Statements.lean` are merged here so
  that this relation package can import both endpoints without the duplicate
  module name `Theory`.

  已接受右端理论 TH-000123 v3（提交 sub_f0d5d712475f76165e1a039c）的接口副本。
  声明名与签名逐字保留；仅合并模块导入，以便本关系工件同时引用两端。
-/
import ChemLean.Kernel.StatMech
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-
  Theory TH-000123 — Boltzmann–Gibbs Statistical Entropy
  Definitions module.

  All objects formalized here are those declared by the theory card:
  a normalized discrete distribution on a finite microstate space, the Gibbs
  entropy `S_G = -k_B ∑ p_i log p_i` with the convention `0 log 0 = 0`, the
  uniform distribution `p_i = 1/Ω`, and the Boltzmann entropy `S = k_B log Ω`.
  Nothing else (no dynamics, no temperature, no Hamiltonian) is introduced.

  理论卡 TH-000123 —— Boltzmann–Gibbs 统计熵，定义模块。

  这里形式化的对象全部来自理论卡：有限微观状态空间上的归一化离散分布、
  取约定 `0 log 0 = 0` 的 Gibbs 熵 `S_G = -k_B ∑ p_i log p_i`、均匀分布
  `p_i = 1/Ω` 以及 Boltzmann 熵 `S = k_B log Ω`。不引入动力学、温度或
  Hamiltonian 等额外结构。
-/

open scoped BigOperators

namespace Boltz

/-- The Gibbs entropy summand `-p log p`.

Mathlib's `Real.negMulLog x = -x * Real.log x` automatically implements the
convention `0 log 0 = 0`, because `Real.log 0 = 0` and hence
`Real.negMulLog 0 = 0`. We keep a dedicated name so that every appearance of
the card's convention in the artifact is visible.

Gibbs 熵的被加项 `-p log p`。

Mathlib 的 `Real.negMulLog x = -x * Real.log x` 自动实现约定 `0 log 0 = 0`：
`Real.log 0 = 0`，故 `Real.negMulLog 0 = 0`。这里保留专用名字，使工件中
理论卡约定的每一次出现都可见。
-/
noncomputable def entropyTerm (x : ℝ) : ℝ := Real.negMulLog x

/-- Gibbs entropy in units of Boltzmann's constant: `S_G / k_B = -∑_i p_i log p_i`.

Gibbs 熵除以 Boltzmann 常数：`S_G / k_B = -∑_i p_i log p_i`。
-/
noncomputable def shannonEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, entropyTerm (p i)

/-- Gibbs entropy `S_G = -k_B ∑_i p_i log p_i` of a discrete distribution `p`.

离散分布 `p` 的 Gibbs 熵 `S_G = -k_B ∑_i p_i log p_i`。
-/
noncomputable def gibbsEntropy (kB : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  kB * shannonEntropy p

/-- Boltzmann entropy `S = k_B log Ω` for `Ω` accessible microstates.

`Ω` 个可及微观状态下的 Boltzmann 熵 `S = k_B log Ω`。
-/
noncomputable def boltzmannEntropy (kB : ℝ) (Ω : ℕ) : ℝ :=
  kB * Real.log (Ω : ℝ)

/-- The microcanonical uniform distribution `p_i = 1/Ω` on a finite state space,
where `Ω = Fintype.card ι`.

有限状态空间上的微正则均匀分布 `p_i = 1/Ω`，其中 `Ω = Fintype.card ι`。
-/
noncomputable def uniformDist (ι : Type*) [Fintype ι] : ι → ℝ :=
  fun _ => ((Fintype.card ι : ℝ))⁻¹

/-- Number of accessible microstates `Ω` of a finite state space, as a real number.

有限状态空间的可及微观状态数 `Ω`（实数形式）。
-/
noncomputable def stateCount (ι : Type*) [Fintype ι] : ℝ := (Fintype.card ι : ℝ)

/-- Pointwise entropy deficit
`d_i = (1 - Ω p_i) - (-Ω p_i log (Ω p_i))`.

It is the Gibbs-inequality slack at state `i`: it is nonnegative for every
`p_i ≥ 0`, and it vanishes exactly when `p_i = 1/Ω`. Summing the deficits
yields `Ω (log Ω - S_G/k_B)`, which is the quantitative content of the
maximum-entropy statement.

逐点熵亏空 `d_i = (1 - Ω p_i) - (-Ω p_i log (Ω p_i))`。

它是状态 `i` 处的 Gibbs 不等式松弛量：对任意 `p_i ≥ 0` 非负，且恰在
`p_i = 1/Ω` 时为零。亏空求和给出 `Ω (log Ω - S_G/k_B)`，即最大熵
陈述的定量内容。
-/
noncomputable def entropyDeficit {ι : Type*} [Fintype ι] (p : ι → ℝ) (i : ι) : ℝ :=
  (1 - stateCount ι * p i) - entropyTerm (stateCount ι * p i)

end Boltz

/-
  Theory TH-000123 — Boltzmann–Gibbs Statistical Entropy
  Proofs module.

  Technical lemmas used by `Statements.lean`:

  * `entropyTerm_mul`, `entropyTerm_le_one_sub_self`, `entropyTerm_lt_one_sub_self`
    are the structural inequalities for `-x log x` (Gibbs' inequality in
    summand form).
  * `sum_entropyTerm_eq` is the scaling identity
    `∑ -Ωp_i log(Ωp_i) = Ω ∑ -p_i log p_i + log Ω · ∑ p_i` used to convert the
    summand inequality into the maximum-entropy bound.
  * `sum_entropyTerm_le_log`, `sum_entropyTerm_lt_log`,
    `sum_entropyTerm_eq_log_iff` are the maximum, strict-maximum, and uniqueness
    statements at the level of `S_G / k_B`.
  * `entropyTerm_mix` is the pointwise concavity of `-x log x` obtained from
    `Real.concaveOn_negMulLog`.

  理论卡 TH-000123 —— Boltzmann–Gibbs 统计熵，证明模块。

  `Statements.lean` 所用的技术引理：

  * `entropyTerm_mul`、`entropyTerm_le_one_sub_self`、`entropyTerm_lt_one_sub_self`
    是 `-x log x` 的结构不等式（逐项形式的 Gibbs 不等式）。
  * `sum_entropyTerm_eq` 是标度恒等式
    `∑ -Ωp_i log(Ωp_i) = Ω ∑ -p_i log p_i + log Ω · ∑ p_i`，用于把逐项不等式
    转成最大熵界。
  * `sum_entropyTerm_le_log`、`sum_entropyTerm_lt_log`、`sum_entropyTerm_eq_log_iff`
    分别是 `S_G / k_B` 层面的最大值、严格最大值与唯一性陈述。
  * `entropyTerm_mix` 是由 `Real.concaveOn_negMulLog` 得到的 `-x log x` 的逐点凹性。
-/

open scoped BigOperators

namespace Boltz

variable {ι : Type*} [Fintype ι]

/-! ### Summand-level facts for `-x log x` -/

/-- `-x log x ≥ 0` on `[0,1]`. -/
lemma entropyTerm_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ entropyTerm x :=
  Real.negMulLog_nonneg h0 h1

/-- Multiplicativity identity `-(xy) log(xy) = y(-x log x) + x(-y log y)`.

This identity is the algebraic core of the scaling argument: it holds for all
real `x`, `y`, including `0`, thanks to the `0 log 0 = 0` convention.
-/
lemma entropyTerm_mul (x y : ℝ) : entropyTerm (x * y) = y * entropyTerm x + x * entropyTerm y :=
  Real.negMulLog_mul x y

/-- Gibbs' inequality in summand form: `-x log x ≤ 1 - x` for `x ≥ 0`. -/
lemma entropyTerm_le_one_sub_self {x : ℝ} (h0 : 0 ≤ x) : entropyTerm x ≤ 1 - x :=
  Real.negMulLog_le_one_sub_self h0

/-- Strict Gibbs' inequality in summand form: `-x log x < 1 - x` for `x ≥ 0`, `x ≠ 1`. -/
lemma entropyTerm_lt_one_sub_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≠ 1) :
    entropyTerm x < 1 - x :=
  Real.negMulLog_lt_one_sub_self h0 h1

/-- Equality case of Gibbs' inequality: `-x log x = 1 - x` holds exactly at `x = 1`. -/
lemma entropyTerm_eq_one_sub_self_iff {x : ℝ} (h0 : 0 ≤ x) :
    entropyTerm x = 1 - x ↔ x = 1 := by
  constructor
  · intro h
    by_contra hx
    exact absurd h (ne_of_lt (entropyTerm_lt_one_sub_self h0 hx))
  · rintro rfl
    simp [entropyTerm]

/-- Value at the reciprocal: `-(1/x) log(1/x) = (1/x) log x` for `x > 0`. -/
lemma entropyTerm_inv {x : ℝ} (_hx : 0 < x) :
    entropyTerm x⁻¹ = x⁻¹ * Real.log x := by
  unfold entropyTerm
  rw [Real.negMulLog_def]
  simp only
  rw [Real.log_inv]
  ring

/-- Pointwise concavity of `-x log x` on `[0, ∞)`. -/
lemma entropyTerm_mix {x y a : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a * entropyTerm x + (1 - a) * entropyTerm y ≤
      entropyTerm (a * x + (1 - a) * y) := by
  have h := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy)
    ha0 (by linarith : 0 ≤ 1 - a) (by ring : a + (1 - a) = 1)
  simpa [entropyTerm, smul_eq_mul] using h

/-! ### Scaling identity for a finite sum -/

/-- The microstate count `Ω` is nonnegative. -/
lemma stateCount_nonneg : 0 ≤ stateCount ι := by
  rw [stateCount]
  positivity

/-- The microstate count `Ω` is positive for a nonempty state space. -/
lemma stateCount_pos [Nonempty ι] : 0 < stateCount ι := by
  rw [stateCount]
  exact_mod_cast Fintype.card_pos

/-- Sum of a constant over a finite type. -/
lemma sum_const_univ (c : ℝ) : ∑ _i : ι, c = stateCount ι * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, stateCount]

/-- Scaling identity for the Gibbs entropy sum:
`∑_i (-Ω p_i log(Ω p_i)) = Ω (∑_i -p_i log p_i) + (-Ω log Ω) (∑_i p_i)`.
-/
lemma sum_entropyTerm_eq (Ω : ℝ) (p : ι → ℝ) :
    ∑ i, entropyTerm (Ω * p i) =
      Ω * (∑ i, entropyTerm (p i)) + entropyTerm Ω * ∑ i, p i := by
  have hterm : ∀ i, entropyTerm (Ω * p i) = p i * entropyTerm Ω + Ω * entropyTerm (p i) := by
    intro i
    rw [entropyTerm_mul]
  calc ∑ i, entropyTerm (Ω * p i)
      = ∑ i, (p i * entropyTerm Ω + Ω * entropyTerm (p i)) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = (∑ i, p i * entropyTerm Ω) + ∑ i, (Ω * entropyTerm (p i)) :=
        Finset.sum_add_distrib
    _ = (∑ i, p i) * entropyTerm Ω + Ω * (∑ i, entropyTerm (p i)) := by
        rw [Finset.sum_mul]
        rw [Finset.mul_sum]
    _ = Ω * (∑ i, entropyTerm (p i)) + entropyTerm Ω * ∑ i, p i := by
        ring

/-- The total Gibbs-inequality slack vanishes:
`∑_i (1 - Ω p_i) = 0` for a normalized distribution.
-/
lemma sum_one_sub_mul (p : ι → ℝ) (hsum : ∑ i, p i = 1) :
    ∑ i, (1 - stateCount ι * p i) = 0 := by
  have h1 : ∑ i, stateCount ι * p i = stateCount ι := by
    rw [← Finset.mul_sum, hsum, mul_one]
  rw [Finset.sum_sub_distrib, h1, sum_const_univ, mul_one, sub_self]

/-! ### The maximum-entropy bound -/

/-- Maximum-entropy bound at the level of `S_G / k_B`:
for any normalized distribution on a nonempty finite state space,
`∑_i -p_i log p_i ≤ log Ω`.
-/
theorem sum_entropyTerm_le_log [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) : ∑ i, entropyTerm (p i) ≤ Real.log (stateCount ι) := by
  have hΩ : 0 < stateCount ι := stateCount_pos
  have hpt : ∀ i, 0 ≤ stateCount ι * p i := fun i =>
    mul_nonneg (le_of_lt hΩ) (hp i)
  have hle : ∑ i, entropyTerm (stateCount ι * p i) ≤ ∑ i, (1 - stateCount ι * p i) :=
    Finset.sum_le_sum fun i _ => entropyTerm_le_one_sub_self (hpt i)
  rw [sum_one_sub_mul p hsum] at hle
  have hkey :
      stateCount ι * (∑ i, entropyTerm (p i)) + entropyTerm (stateCount ι) * ∑ i, p i ≤ 0 := by
    rw [← sum_entropyTerm_eq]
    exact hle
  rw [hsum, mul_one] at hkey
  have hlog : entropyTerm (stateCount ι) = -(stateCount ι * Real.log (stateCount ι)) := by
    unfold entropyTerm
    rw [Real.negMulLog_def]
    ring
  rw [hlog] at hkey
  have hS : (∑ i, entropyTerm (p i)) * stateCount ι ≤ Real.log (stateCount ι) * stateCount ι := by
    linarith
  exact le_of_mul_le_mul_right hS hΩ

/-- Strict form: if some state has `p_i ≠ 1/Ω`, the bound is strict. -/
theorem sum_entropyTerm_lt_log [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (hne : ∃ i, p i ≠ (stateCount ι)⁻¹) :
    ∑ i, entropyTerm (p i) < Real.log (stateCount ι) := by
  obtain ⟨j, hj⟩ := hne
  have hΩ : 0 < stateCount ι := stateCount_pos
  have hΩne : stateCount ι ≠ 0 := ne_of_gt hΩ
  have hpt : ∀ i, 0 ≤ stateCount ι * p i := fun i =>
    mul_nonneg (le_of_lt hΩ) (hp i)
  have hne1 : stateCount ι * p j ≠ 1 := by
    intro h
    have h' : (stateCount ι)⁻¹ * (stateCount ι * p j) = (stateCount ι)⁻¹ * 1 := by rw [h]
    rw [← mul_assoc, inv_mul_cancel₀ hΩne, one_mul, mul_one] at h'
    exact hj h'
  have hle : ∑ i, entropyTerm (stateCount ι * p i) ≤ ∑ i, (1 - stateCount ι * p i) :=
    Finset.sum_le_sum fun i _ => entropyTerm_le_one_sub_self (hpt i)
  have hlt : ∑ i, entropyTerm (stateCount ι * p i) < ∑ i, (1 - stateCount ι * p i) := by
    refine Finset.sum_lt_sum (fun i _ => entropyTerm_le_one_sub_self (hpt i))
      ⟨j, Finset.mem_univ j, entropyTerm_lt_one_sub_self (hpt j) hne1⟩
  rw [sum_one_sub_mul p hsum] at hlt
  have hkey :
      stateCount ι * (∑ i, entropyTerm (p i)) + entropyTerm (stateCount ι) * ∑ i, p i < 0 := by
    rw [← sum_entropyTerm_eq]
    exact hlt
  rw [hsum, mul_one] at hkey
  have hlog : entropyTerm (stateCount ι) = -(stateCount ι * Real.log (stateCount ι)) := by
    unfold entropyTerm
    rw [Real.negMulLog_def]
    ring
  rw [hlog] at hkey
  have hS : (∑ i, entropyTerm (p i)) * stateCount ι < Real.log (stateCount ι) * stateCount ι := by
    linarith
  exact lt_of_mul_lt_mul_right hS hΩ.le

/-! ### Equality case: uniqueness of the uniform maximizer -/

/-- Each summand-deficit is nonnegative. -/
lemma entropyDeficit_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (i : ι) :
    0 ≤ entropyDeficit p i := by
  have hpt : 0 ≤ stateCount ι * p i := mul_nonneg stateCount_nonneg (hp i)
  have h := entropyTerm_le_one_sub_self hpt
  unfold entropyDeficit
  exact sub_nonneg.mpr h

/-- The sum of all summand-deficits equals `-∑_i (-Ω p_i log(Ω p_i))`. -/
lemma sum_entropyDeficit (p : ι → ℝ) (hsum : ∑ i, p i = 1) :
    ∑ i, entropyDeficit p i = -∑ i, entropyTerm (stateCount ι * p i) := by
  have h1 : ∑ i, (1 - stateCount ι * p i) = 0 := sum_one_sub_mul p hsum
  unfold entropyDeficit
  rw [Finset.sum_sub_distrib, h1, zero_sub]

/-- Uniqueness at the level of `S_G / k_B`: equality in the maximum-entropy bound
forces the uniform distribution.
-/
theorem sum_entropyTerm_eq_log_iff [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    (∑ i, entropyTerm (p i) = Real.log (stateCount ι)) ↔
      ∀ i, p i = (stateCount ι)⁻¹ := by
  have hΩ : 0 < stateCount ι := stateCount_pos
  have hΩne : stateCount ι ≠ 0 := ne_of_gt hΩ
  constructor
  · intro h
    have hlog : entropyTerm (stateCount ι) = -(stateCount ι * Real.log (stateCount ι)) := by
      unfold entropyTerm
      rw [Real.negMulLog_def]
      ring
    have hzero : ∑ i, entropyTerm (stateCount ι * p i) = 0 := by
      rw [sum_entropyTerm_eq, hsum, mul_one, h, hlog]
      ring
    have hdefzero : ∑ i, entropyDeficit p i = 0 := by
      rw [sum_entropyDeficit p hsum, hzero, neg_zero]
    have hall : ∀ i ∈ (Finset.univ : Finset ι), entropyDeficit p i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => entropyDeficit_nonneg hp i)).mp hdefzero
    intro i
    have hi : entropyTerm (stateCount ι * p i) = 1 - stateCount ι * p i := by
      have h := hall i (Finset.mem_univ i)
      unfold entropyDeficit at h
      linarith
    have hpt : 0 ≤ stateCount ι * p i := mul_nonneg (le_of_lt hΩ) (hp i)
    have h1 : stateCount ι * p i = 1 := (entropyTerm_eq_one_sub_self_iff hpt).mp hi
    have h2 : (stateCount ι)⁻¹ * (stateCount ι * p i) = (stateCount ι)⁻¹ * 1 := by rw [h1]
    rw [← mul_assoc, inv_mul_cancel₀ hΩne, one_mul, mul_one] at h2
    exact h2
  · intro huni
    have hterm : ∀ i, entropyTerm (p i) = (stateCount ι)⁻¹ * Real.log (stateCount ι) := by
      intro i
      rw [huni i]
      exact entropyTerm_inv hΩ
    calc ∑ i, entropyTerm (p i)
        = ∑ _i : ι, ((stateCount ι)⁻¹ * Real.log (stateCount ι)) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = stateCount ι * ((stateCount ι)⁻¹ * Real.log (stateCount ι)) := sum_const_univ _
      _ = Real.log (stateCount ι) := by
          field_simp

end Boltz

/-
  Theory TH-000123 — Boltzmann–Gibbs Statistical Entropy
  Statements module: the card's four assertions as machine-checked theorems.

  Mapping to the theory card:
  * Boltzmann microcanonical form `S = k_B log Ω`  → `gibbsEntropy_uniform`
  * Gibbs entropy `S_G = -k_B ∑ p_i log p_i` (with `0 log 0 = 0`) → `gibbsEntropy`
  * Maximum at `p_i = 1/Ω` with value `k_B log Ω`, uniquely → `gibbsEntropy_max_uniform`
    (plus `gibbsEntropy_le_boltzmann`, `gibbsEntropy_lt_boltzmann`,
    `gibbsEntropy_eq_boltzmann_iff`)
  * Concavity `S_G[λp+(1-λ)q] ≥ λS_G[p]+(1-λ)S_G[q]` → `gibbsEntropy_mix_ge`
  * Instantiation on the shared kernel canonical ensemble → `ensemble_entropy_le`

  理论卡 TH-000123 —— Boltzmann–Gibbs 统计熵，陈述模块：理论卡的四条断言
  作为机器可检验定理。

  与理论卡的映射：
  * Boltzmann 微正则形式 `S = k_B log Ω` → `gibbsEntropy_uniform`
  * Gibbs 熵 `S_G = -k_B ∑ p_i log p_i`（约定 `0 log 0 = 0`）→ `gibbsEntropy`
  * 在 `p_i = 1/Ω` 处取得最大值 `k_B log Ω` 且唯一 → `gibbsEntropy_max_uniform`
    （另有 `gibbsEntropy_le_boltzmann`、`gibbsEntropy_lt_boltzmann`、
    `gibbsEntropy_eq_boltzmann_iff`）
  * 凹性 `S_G[λp+(1-λ)q] ≥ λS_G[p]+(1-λ)S_G[q]` → `gibbsEntropy_mix_ge`
  * 在共享 kernel 正则系综上实例化 → `ensemble_entropy_le`
-/

open scoped BigOperators

namespace Boltz

variable {ι : Type*} [Fintype ι]

/-! ### 1. Boltzmann's microcanonical formula -/

/-- **Boltzmann entropy from the uniform distribution.**
For a nonempty finite state space with `Ω = Fintype.card ι` microstates, the
Gibbs entropy of the uniform distribution `p_i = 1/Ω` equals `k_B log Ω`.

**由均匀分布得到 Boltzmann 熵。**
对非空有限状态空间（微观状态数 `Ω = Fintype.card ι`），均匀分布
`p_i = 1/Ω` 的 Gibbs 熵等于 `k_B log Ω`。
-/
theorem gibbsEntropy_uniform (kB : ℝ) [Nonempty ι] :
    gibbsEntropy kB (uniformDist ι) = boltzmannEntropy kB (Fintype.card ι) := by
  have hΩ : 0 < stateCount ι := stateCount_pos
  have hterm : ∀ i : ι, entropyTerm (uniformDist ι i) =
      (stateCount ι)⁻¹ * Real.log (stateCount ι) := by
    intro i
    exact entropyTerm_inv hΩ
  unfold gibbsEntropy shannonEntropy boltzmannEntropy
  congr 1
  calc ∑ i : ι, entropyTerm (uniformDist ι i)
      = ∑ _i : ι, ((stateCount ι)⁻¹ * Real.log (stateCount ι)) :=
        Finset.sum_congr rfl fun i _ => hterm i
    _ = stateCount ι * ((stateCount ι)⁻¹ * Real.log (stateCount ι)) := sum_const_univ _
    _ = Real.log (stateCount ι) := by
        field_simp

/-! ### 2. Maximum-entropy bound and its value -/

/-- **Gibbs entropy is bounded by the Boltzmann entropy.**
For any normalized distribution `p` on `Ω` states, `S_G[p] ≤ k_B log Ω`.

**Gibbs 熵被 Boltzmann 熵控制。**
对 `Ω` 个状态上的任意归一化分布 `p`，`S_G[p] ≤ k_B log Ω`。
-/
theorem gibbsEntropy_le_boltzmann {kB : ℝ} (hkB : 0 ≤ kB) [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    gibbsEntropy kB p ≤ boltzmannEntropy kB (Fintype.card ι) := by
  unfold gibbsEntropy boltzmannEntropy
  exact mul_le_mul_of_nonneg_left (sum_entropyTerm_le_log hp hsum) hkB

/-- **Strict maximum-entropy bound.**
If some state carries probability different from `1/Ω`, the Gibbs entropy is
*strictly* below `k_B log Ω`.

**严格最大熵界。**
若某状态的概率不等于 `1/Ω`，则 Gibbs 熵*严格*小于 `k_B log Ω`。
-/
theorem gibbsEntropy_lt_boltzmann {kB : ℝ} (hkB : 0 < kB) [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hne : ∃ i, p i ≠ (stateCount ι)⁻¹) :
    gibbsEntropy kB p < boltzmannEntropy kB (Fintype.card ι) := by
  unfold gibbsEntropy boltzmannEntropy
  exact mul_lt_mul_of_pos_left (sum_entropyTerm_lt_log hp hsum hne) hkB

/-- **Uniqueness of the maximizer.**
For a positive Boltzmann constant, the Gibbs entropy equals `k_B log Ω` exactly
for the uniform distribution `p_i = 1/Ω`.

**最大点的唯一性。**
当 Boltzmann 常数为正时，Gibbs 熵等于 `k_B log Ω` 当且仅当分布为均匀分布
`p_i = 1/Ω`。
-/
theorem gibbsEntropy_eq_boltzmann_iff {kB : ℝ} (hkB : 0 < kB) [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (gibbsEntropy kB p = boltzmannEntropy kB (Fintype.card ι) ↔
      ∀ i, p i = (stateCount ι)⁻¹) := by
  unfold gibbsEntropy shannonEntropy boltzmannEntropy
  constructor
  · intro h
    exact (sum_entropyTerm_eq_log_iff hp hsum).mp (mul_left_cancel₀ hkB.ne' h)
  · intro h
    rw [(sum_entropyTerm_eq_log_iff hp hsum).mpr h]
    simp [stateCount]

/-- **Main result: the uniform distribution is the unique Gibbs-entropy maximizer.**
Among all normalized distributions on a finite state space with `Ω` states,
the Gibbs entropy is at most its value at the uniform distribution, equality
holds exactly at the uniform distribution, and that value is the Boltzmann
entropy `k_B log Ω`.

**主定理：均匀分布是 Gibbs 熵的唯一最大点。**
在 `Ω` 个状态的有限状态空间上的所有归一化分布中，Gibbs 熵不超过均匀分布
处的取值，等号成立当且仅当分布为均匀分布，而该取值正是 Boltzmann 熵
`k_B log Ω`。
-/
theorem gibbsEntropy_max_uniform {kB : ℝ} (hkB : 0 < kB) [Nonempty ι]
    (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    gibbsEntropy kB p ≤ gibbsEntropy kB (uniformDist ι) ∧
      (gibbsEntropy kB p = gibbsEntropy kB (uniformDist ι) ↔ p = uniformDist ι) ∧
      gibbsEntropy kB (uniformDist ι) = boltzmannEntropy kB (Fintype.card ι) := by
  have hval : gibbsEntropy kB (uniformDist ι) = boltzmannEntropy kB (Fintype.card ι) :=
    gibbsEntropy_uniform kB
  refine ⟨?_, ?_, hval⟩
  · rw [hval]
    exact gibbsEntropy_le_boltzmann hkB.le p hp hsum
  · rw [hval]
    constructor
    · intro h
      funext i
      have h' := (gibbsEntropy_eq_boltzmann_iff hkB p hp hsum).mp h i
      simpa [uniformDist, stateCount] using h'
    · intro h
      rw [h]
      exact hval

/-! ### 3. Concavity of the Gibbs entropy -/

/-- **Concavity in the probability distribution.**
For `λ ∈ [0,1]` and nonnegative `p`, `q`,
`S_G[λp+(1-λ)q] ≥ λ S_G[p] + (1-λ) S_G[q]`.

**关于概率分布的凹性。**
对 `λ ∈ [0,1]` 与逐点非负的 `p`、`q`，
`S_G[λp+(1-λ)q] ≥ λ S_G[p] + (1-λ) S_G[q]`。
-/
theorem gibbsEntropy_mix_ge {kB : ℝ} (hkB : 0 ≤ kB) (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    lam * gibbsEntropy kB p + (1 - lam) * gibbsEntropy kB q ≤
      gibbsEntropy kB (fun i => lam * p i + (1 - lam) * q i) := by
  have hmix : ∀ i, lam * entropyTerm (p i) + (1 - lam) * entropyTerm (q i) ≤
      entropyTerm (lam * p i + (1 - lam) * q i) :=
    fun i => entropyTerm_mix (hp i) (hq i) hlam0 hlam1
  have hsum : ∑ i, (lam * entropyTerm (p i) + (1 - lam) * entropyTerm (q i)) ≤
      ∑ i, entropyTerm (lam * p i + (1 - lam) * q i) :=
    Finset.sum_le_sum fun i _ => hmix i
  have hdist : ∑ i, (lam * entropyTerm (p i) + (1 - lam) * entropyTerm (q i)) =
      lam * (∑ i, entropyTerm (p i)) + (1 - lam) * (∑ i, entropyTerm (q i)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [hdist] at hsum
  have hscale : kB * (lam * (∑ i, entropyTerm (p i)) +
      (1 - lam) * (∑ i, entropyTerm (q i))) ≤
      kB * (∑ i, entropyTerm (lam * p i + (1 - lam) * q i)) :=
    mul_le_mul_of_nonneg_left hsum hkB
  unfold gibbsEntropy shannonEntropy
  nlinarith [hscale]

/-! ### 4. Instantiation on the shared kernel canonical ensemble -/

/-- **Kernel bridge: the canonical-ensemble entropy obeys the bound.**
For any `ChemLean.Kernel.DiscreteEnsemble` on `Ω` states (positive degeneracies,
positive inverse temperature), the Gibbs entropy of its normalized Boltzmann
probabilities is at most `k_B log Ω`.

**Kernel 桥接：正则系综熵满足该上界。**
对任意 `Ω` 个状态上的 `ChemLean.Kernel.DiscreteEnsemble`（正简并度、正逆温度），
其归一化 Boltzmann 概率的 Gibbs 熵不超过 `k_B log Ω`。
-/
theorem ensemble_entropy_le (E : ChemLean.Kernel.DiscreteEnsemble ι) {kB : ℝ}
    (hkB : 0 < kB) :
    gibbsEntropy kB E.prob ≤ boltzmannEntropy kB (Fintype.card ι) := by
  haveI : Nonempty ι := E.nonempty
  exact gibbsEntropy_le_boltzmann hkB.le E.prob (fun i => (E.prob_pos i).le) E.sum_prob_eq_one

/-- **Kernel bridge: equality forces the canonical ensemble to be uniform.**
For the kernel canonical ensemble, its Gibbs entropy reaches `k_B log Ω` exactly
when all Boltzmann probabilities equal `1/Ω`.

**Kernel 桥接：等号迫使正则系综为均匀分布。**
对 kernel 正则系综，其 Gibbs 熵达到 `k_B log Ω` 当且仅当所有 Boltzmann 概率
都等于 `1/Ω`。
-/
theorem ensemble_entropy_eq_iff (E : ChemLean.Kernel.DiscreteEnsemble ι) {kB : ℝ}
    (hkB : 0 < kB) :
    (gibbsEntropy kB E.prob = boltzmannEntropy kB (Fintype.card ι) ↔
      ∀ i, E.prob i = (stateCount ι)⁻¹) := by
  haveI : Nonempty ι := E.nonempty
  exact gibbsEntropy_eq_boltzmann_iff hkB E.prob (fun i => (E.prob_pos i).le)
    E.sum_prob_eq_one

/-! ### 5. Non-triviality witnesses -/

/-- A concrete two-state distribution used as a non-triviality witness. -/
noncomputable def twoState : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- A concrete point mass at the first of two states. -/
noncomputable def diracZero : Fin 2 → ℝ := ![1, 0]

/-- A concrete point mass at the second of two states. -/
noncomputable def diracOne : Fin 2 → ℝ := ![0, 1]

/-- **Non-triviality: the two-state uniform value is positive.**
The Boltzmann entropy of a two-state microcanonical ensemble is `k_B log 2`, which
is strictly positive for `k_B > 0`; hence the maximum-entropy statement is not
vacuous.

**非平凡性：二态均匀分布取值严格为正。**
二态微正则系综的 Boltzmann 熵为 `k_B log 2`，在 `k_B > 0` 时严格为正，故
最大熵陈述并非空谈。
-/
theorem nontriviality_uniform_two {kB : ℝ} (hkB : 0 < kB) :
    gibbsEntropy kB (uniformDist (Fin 2)) = kB * Real.log 2 ∧
      0 < gibbsEntropy kB (uniformDist (Fin 2)) := by
  have h : gibbsEntropy kB (uniformDist (Fin 2)) = boltzmannEntropy kB (Fintype.card (Fin 2)) :=
    gibbsEntropy_uniform kB
  have h2 : boltzmannEntropy kB (Fintype.card (Fin 2)) = kB * Real.log 2 := by
    unfold boltzmannEntropy
    rw [Fintype.card_fin]
    norm_num
  refine ⟨h.trans h2, ?_⟩
  rw [h.trans h2]
  exact mul_pos hkB (Real.log_pos (by norm_num))

/-- **Non-triviality: the uniform distribution really is a probability vector.**
The hypotheses of the main theorem (`0 ≤ p_i`, `∑ p_i = 1`) are satisfiable at
`Ω = 2`, so the statement is not vacuous.

**非平凡性：均匀分布确实是概率向量。**
主定理的假设（`0 ≤ p_i`、`∑ p_i = 1`）在 `Ω = 2` 时可满足，故陈述并非空谈。
-/
theorem nontriviality_uniform_is_prob :
    (∀ i : Fin 2, 0 ≤ uniformDist (Fin 2) i) ∧ ∑ i, uniformDist (Fin 2) i = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [uniformDist, Fintype.card_fin]
  · rw [Fin.sum_univ_two]
    norm_num [uniformDist, Fintype.card_fin]

/-- **Non-triviality: the bound is attained strictly at the uniform point.**
The non-uniform two-state distribution `(1/4, 3/4)` has Gibbs entropy strictly
below the uniform value, so the uniqueness part of the main theorem carries
content.

**非平凡性：上界在均匀点处严格取得。**
非均匀二态分布 `(1/4, 3/4)` 的 Gibbs 熵严格低于均匀分布处的取值，因此主定理
的唯一性部分具有实质内容。
-/
theorem nontriviality_two_state_strict {kB : ℝ} (hkB : 0 < kB) :
    gibbsEntropy kB twoState < gibbsEntropy kB (uniformDist (Fin 2)) := by
  have hval : gibbsEntropy kB (uniformDist (Fin 2)) =
      boltzmannEntropy kB (Fintype.card (Fin 2)) := gibbsEntropy_uniform kB
  rw [hval]
  refine gibbsEntropy_lt_boltzmann hkB twoState ?_ ?_ ?_
  · intro i
    fin_cases i <;> norm_num [twoState]
  · rw [Fin.sum_univ_two]
    norm_num [twoState]
  · refine ⟨0, ?_⟩
    norm_num [twoState, stateCount]

/-- **Non-triviality: the concavity inequality is strict at a concrete mixing.**
Mixing the two point masses with `λ = 1/2` yields the uniform distribution, whose
Gibbs entropy is `log 2 > 0`, while both point masses have Gibbs entropy `0`.

**非平凡性：凹性不等式在具体混合处是严格的。**
以 `λ = 1/2` 混合两个点质量得到均匀分布，其 Gibbs 熵为 `log 2 > 0`，而两个
点质量的 Gibbs 熵均为 `0`。
-/
theorem nontriviality_mix_strict :
    (1 / 2) * gibbsEntropy 1 diracZero + (1 / 2) * gibbsEntropy 1 diracOne <
      gibbsEntropy 1 (fun i => (1 / 2) * diracZero i + (1 / 2) * diracOne i) := by
  have h1 : gibbsEntropy 1 diracZero = 0 := by
    simp [gibbsEntropy, shannonEntropy, entropyTerm, diracZero, Fin.sum_univ_two]
  have h2 : gibbsEntropy 1 diracOne = 0 := by
    simp [gibbsEntropy, shannonEntropy, entropyTerm, diracOne, Fin.sum_univ_two]
  have hfun : (fun i : Fin 2 => (1 / 2) * diracZero i + (1 / 2) * diracOne i) =
      uniformDist (Fin 2) := by
    funext i
    fin_cases i <;> norm_num [diracZero, diracOne, uniformDist]
  have h3 : gibbsEntropy 1 (fun i : Fin 2 => (1 / 2) * diracZero i + (1 / 2) * diracOne i) =
      Real.log 2 := by
    rw [hfun]
    have h := gibbsEntropy_uniform (ι := Fin 2) (kB := 1)
    simpa [boltzmannEntropy, Fintype.card_fin] using h
  rw [h1, h2, h3]
  norm_num
  exact Real.log_pos (by norm_num)

end Boltz
