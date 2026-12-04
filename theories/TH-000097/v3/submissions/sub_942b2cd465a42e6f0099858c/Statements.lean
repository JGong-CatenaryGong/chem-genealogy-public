import Proofs

/-!
  Theory TH-000097 — Multiexponential Decay Lifetime Moments and Ordering
  (多指数衰减的寿命矩与次序关系)
  Statements module / 陈述模块.

  【中文】本模块把理论卡的陈述打包为命题，并给出主定理：
  * `IntegralMomentStatement` — $\int_0^\infty I(t)\,dt=\sum_ia_i\tau_i$ 且
    $\int_0^\infty tI(t)\,dt=\sum_ia_i\tau_i^2$；
  * `ClosedFormStatement` — $\tau_I=\sum_ia_i\tau_i^2\big/\sum_ja_j\tau_j$；
  * `VarianceDifferenceStatement` — $\tau_I-\tau_A$ 等于以 $a_i/A$ 为权重的寿命方差除以
    $\sum_ia_i\tau_i/A$；
  * `OrderingStatement` — $\tau_I\ge\tau_A$；
  * `EqualityStatement` — 等号成立当且仅当所有 $a_i>0$ 的组分具有相同 $\tau_i$；
  * `LifetimeMomentsStatement` — 上述五部分的合取；
  * `fltmom_main` — 主定理（`primary_declaration`）；
  * `fltmom_unpacked` — 不经模型结构、直接对原始振幅与寿命数组陈述同一结论的解包定理。

  [English] This module packages the Theory Card statements as propositions and proves the main
  theorems:
  * `IntegralMomentStatement` — $\int_0^\infty I(t)\,dt=\sum_ia_i\tau_i$ and
    $\int_0^\infty tI(t)\,dt=\sum_ia_i\tau_i^2$;
  * `ClosedFormStatement` — $\tau_I=\sum_ia_i\tau_i^2\big/\sum_ja_j\tau_j$;
  * `VarianceDifferenceStatement` — $\tau_I-\tau_A$ equals the variance of the lifetimes under
    the weights $a_i/A$ divided by $\sum_ia_i\tau_i/A$;
  * `OrderingStatement` — $\tau_I\ge\tau_A$;
  * `EqualityStatement` — equality holds iff every component with $a_i>0$ has the same $\tau_i$;
  * `LifetimeMomentsStatement` — the conjunction of the five parts;
  * `fltmom_main` — the main theorem (`primary_declaration`);
  * `fltmom_unpacked` — the same conclusions stated directly for raw amplitude and lifetime
    arrays, without the model structure.
-/

namespace FLTMOM

open Real MeasureTheory Set MultiexponentialDecay

/-- Card statement, part 1: the two improper-integral moments of the decay.
    / 卡片陈述第一部分：衰减的两个反常积分矩。 -/
def IntegralMomentStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop :=
  (∫ t : ℝ in Ioi 0, M.intensity t = ∑ i, M.a i * M.τ i) ∧
  (∫ t : ℝ in Ioi 0, t * M.intensity t = ∑ i, M.a i * (M.τ i) ^ 2)

/-- Card statement, part 2: the closed form of the integrated-intensity-weighted mean lifetime.
    / 卡片陈述第二部分：积分强度加权平均寿命的闭式。 -/
def ClosedFormStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop :=
  M.tauI = (∑ i, M.a i * (M.τ i) ^ 2) / (∑ j, M.a j * M.τ j)

/-- Card statement, part 3: the difference of the two averages is the weighted variance of the
    lifetimes divided by `∑ i, a i * τ i / A`.
    / 卡片陈述第三部分：两种平均值之差等于寿命的加权方差除以 $\sum_ia_i\tau_i/A$。 -/
def VarianceDifferenceStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop :=
  M.tauI - M.tauA = M.weightVariance / ((∑ i, M.a i * M.τ i) / (∑ i, M.a i))

/-- Card statement, part 4: the ordering `τ_I ≥ τ_A`.
    / 卡片陈述第四部分：次序关系 $\tau_I\ge\tau_A$。 -/
def OrderingStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop := M.tauA ≤ M.tauI

/-- Card statement, part 5: equality holds iff every component with `a i > 0` has the same `τ i`.
    / 卡片陈述第五部分：等号成立当且仅当所有 $a_i>0$ 的组分具有相同 $\tau_i$。 -/
def EqualityStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop :=
  M.tauI = M.tauA ↔ ∀ i j, M.a i > 0 → M.a j > 0 → M.τ i = M.τ j

/-- The bundled Theory Card statement for a finite nonnegative multiexponential decay.
    / 理论卡对有限非负多指数衰减的打包陈述。 -/
def LifetimeMomentsStatement {n : ℕ} (M : MultiexponentialDecay n) : Prop :=
  IntegralMomentStatement M ∧ ClosedFormStatement M ∧ VarianceDifferenceStatement M ∧
  OrderingStatement M ∧ EqualityStatement M

/-- The two improper-integral moments of the decay.
    / 衰减的两个反常积分矩。 -/
theorem fltmom_integral_moments {n : ℕ} (M : MultiexponentialDecay n) :
    IntegralMomentStatement M :=
  ⟨M.integral_intensity, M.integral_mul_intensity⟩

/-- The closed form of `τ_I`.
    / `τ_I` 的闭式。 -/
theorem fltmom_closed_form {n : ℕ} (M : MultiexponentialDecay n) : ClosedFormStatement M :=
  M.tauI_eq_closed_form

/-- The difference `τ_I - τ_A` is the weighted variance divided by `∑ i, a i * τ i / A`.
    / $\tau_I-\tau_A$ 等于加权方差除以 $\sum_ia_i\tau_i/A$。 -/
theorem fltmom_variance_difference {n : ℕ} (M : MultiexponentialDecay n) :
    VarianceDifferenceStatement M :=
  M.tauI_sub_tauA_eq

/-- The ordering `τ_A ≤ τ_I`.
    / 次序关系 $\tau_A\le\tau_I$。 -/
theorem fltmom_ordering {n : ℕ} (M : MultiexponentialDecay n) : OrderingStatement M :=
  M.tauA_le_tauI

/-- The equality case: `τ_I = τ_A` iff all contributing components share one lifetime.
    / 等号情形：$\tau_I=\tau_A$ 当且仅当所有贡献组分共享同一寿命。 -/
theorem fltmom_equality_iff {n : ℕ} (M : MultiexponentialDecay n) : EqualityStatement M :=
  M.tauI_eq_tauA_iff_uniform

/-- Main theorem of the artifact (`primary_declaration`): for every finite nonnegative
    multiexponential decay `I(t) = ∑ i, a i * exp (-t / τ i)` with `a i ≥ 0`, `τ i > 0` and
    `A = ∑ i, a i > 0`, the two improper-integral moments equal `∑ i, a i * τ i` and
    `∑ i, a i * τ i ^ 2`, the integrated-intensity-weighted mean lifetime is
    `τ_I = ∑ i, a i * τ i ^ 2 / ∑ j, a j * τ j`, the difference `τ_I - τ_A` is the nonnegative
    variance of the lifetimes under the weights `a i / A` divided by `∑ i, a i * τ i / A`,
    `τ_A ≤ τ_I`, and equality holds iff every component with `a i > 0` has the same `τ i`.
    / 本工件主定理（`primary_declaration`）：对任意有限非负多指数衰减
    $I(t)=\sum_ia_ie^{-t/\tau_i}$（$a_i\ge0$、$\tau_i>0$、$A=\sum_ia_i>0$），两个反常积分矩分别等于
    $\sum_ia_i\tau_i$ 与 $\sum_ia_i\tau_i^2$，积分强度加权平均寿命为
    $\tau_I=\sum_ia_i\tau_i^2\big/\sum_ja_j\tau_j$，$\tau_I-\tau_A$ 等于以 $a_i/A$ 为权重的寿命非负方差
    除以 $\sum_ia_i\tau_i/A$，$\tau_A\le\tau_I$，且等号成立当且仅当所有 $a_i>0$ 的组分具有相同 $\tau_i$。 -/
theorem fltmom_main {n : ℕ} (M : MultiexponentialDecay n) : LifetimeMomentsStatement M :=
  ⟨fltmom_integral_moments M, fltmom_closed_form M, fltmom_variance_difference M,
    fltmom_ordering M, fltmom_equality_iff M⟩

/-- Unpacked version of the main theorem: the same conclusions stated directly for raw amplitude
    and lifetime arrays `a, τ : Fin n → ℝ`, with no model structure in the statement. This is the
    "unpacking" theorem required for structures that carry the card assumptions.
    / 主定理的解包版本：直接对原始振幅与寿命数组 $a,\tau:\mathrm{Fin}\,n\to\mathbb{R}$ 陈述同样的结论，
    陈述中不含模型结构；这是承载卡片假设的结构所必需的「解包」定理。 -/
theorem fltmom_unpacked {n : ℕ} (a τ : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hτ : ∀ i, 0 < τ i)
    (hA : 0 < ∑ i, a i) :
    let I : ℝ → ℝ := fun t => ∑ i, a i * Real.exp (-(t / τ i))
    let tauA : ℝ := (∑ i, a i * τ i) / (∑ i, a i)
    let tauI : ℝ := (∫ t : ℝ in Ioi 0, t * I t) / (∫ t : ℝ in Ioi 0, I t)
    (∫ t : ℝ in Ioi 0, I t = ∑ i, a i * τ i) ∧
    (∫ t : ℝ in Ioi 0, t * I t = ∑ i, a i * (τ i) ^ 2) ∧
    (tauI = (∑ i, a i * (τ i) ^ 2) / (∑ j, a j * τ j)) ∧
    (tauI - tauA = (∑ i, (a i / (∑ j, a j)) * (τ i - tauA) ^ 2) /
      ((∑ i, a i * τ i) / (∑ i, a i))) ∧
    (tauA ≤ tauI) ∧
    (tauI = tauA ↔ ∀ i j, a i > 0 → a j > 0 → τ i = τ j) := by
  have h := fltmom_main (MultiexponentialDecay.mk a τ ha hτ hA)
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

end FLTMOM
