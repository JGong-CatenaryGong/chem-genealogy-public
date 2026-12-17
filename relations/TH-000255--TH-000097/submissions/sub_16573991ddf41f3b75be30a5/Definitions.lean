/-
  ChemRelation — bridge layer between TH-000255 (AIEHET: amorphous and
  disordered aggregate heterogeneous confinement, finite weighted sum of
  exponentials with weights `w_i > 0`, `∑ w_i = 1`, rates `λ_i ≥ 0`) and
  TH-000097 (FLTMOM: multiexponential decay lifetime moments and ordering,
  `I(t) = ∑ a_i exp(-t/τ_i)` with `a_i ≥ 0`, `τ_i > 0`, `A = ∑ a_i > 0`).

  Bridge layer / 桥接层.

  The right-hand model is normalized and decoded into the left-hand model on
  its positive-amplitude support:

    `w_i = a_i / A`,  `λ_i = 1 / τ_i`,

  so that `FLTMOM.MultiexponentialDecay.intensity M t =
  A * AIEHET.emission (bridgeModel M) t`.  The support restriction drops the
  zero-amplitude components (which contribute neither to the right intensity
  nor to the right lifetime ordering / equality criterion), and the left
  positive-weight hypothesis is satisfied automatically on the support.

  The inverse mapping is not total: the left interface permits `λ_i = 0`
  (a static component with no finite lifetime) and permits arbitrary finite
  positive weights summing to one, while the right interface has strictly
  positive lifetimes `τ_i > 0` and an overall positive scale `A`.  These
  interface differences are recorded in the candidate space and assumption
  compatibility matrix.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

noncomputable section

open Classical
open scoped BigOperators

namespace ChemRelation

/-- Positive-amplitude support of a right-hand multiexponential decay model.
    / 右侧多指数衰减模型的正振幅支撑集。 -/
abbrev PosSupport {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) : Type :=
  {i : Fin n // 0 < M.a i}

/-- The sum of the amplitudes over the positive-amplitude support equals the
    total amplitude `A = ∑ i, a i`; components with `a i = 0` contribute zero.
    / 正振幅支撑集上的振幅和等于总振幅 `A = ∑ i, a i`；`a i = 0` 的组分贡献为零。 -/
lemma sum_support_eq_total {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    (∑ i : PosSupport M, M.a i.1) = M.totalAmplitude := by
  have hfilter :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < M.a i), M.a i) =
        M.totalAmplitude := by
    rw [Finset.sum_filter]
    unfold FLTMOM.MultiexponentialDecay.totalAmplitude
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : 0 < M.a i
    · simp [hi]
    · have h0 : M.a i = 0 := by linarith [M.ha i]
      simp [h0]
  calc
    (∑ i : PosSupport M, M.a i.1)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < M.a i), M.a i := by
          symm
          exact Finset.sum_subtype _ (by intro x; simp) (fun i => M.a i)
    _ = M.totalAmplitude := hfilter

/-- The sum of the weights `a_i / A` over the positive-amplitude support is
    `1`.  / 正振幅支撑集上的权重和 `∑ a_i / A = 1`。 -/
lemma sum_support_weights {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    (∑ i : PosSupport M, M.a i.1 / M.totalAmplitude) = 1 := by
  rw [← Finset.sum_div, sum_support_eq_total]
  exact div_self (ne_of_gt (FLTMOM.MultiexponentialDecay.totalAmplitude_pos M))

/-- Decode a right-hand multiexponential decay into a left-hand finite
    heterogeneous local-decay model on its positive-amplitude support:
    weights `w_i = a_i / A` and rates `λ_i = 1 / τ_i`.

    / 将右侧多指数衰减解码为正振幅支撑集上的左侧有限异质局部衰减模型：
    权重 `w_i = a_i / A`，速率 `λ_i = 1 / τ_i`。 -/
noncomputable def bridgeModel {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    AIEHET.DecayModel (PosSupport M) where
  w i := M.a i.1 / M.totalAmplitude
  w_pos i := div_pos i.2 (FLTMOM.MultiexponentialDecay.totalAmplitude_pos M)
  w_sum := sum_support_weights M
  rate i := 1 / M.τ i.1
  rate_nonneg i := le_of_lt (one_div_pos.mpr (M.hτ i.1))

/-- The decoded left model has strictly positive rates because right lifetimes
    are strictly positive.  / 由于右侧寿命严格为正，解码后的左模型速率严格为正。 -/
lemma bridgeModel_rate_pos {n : ℕ} (M : FLTMOM.MultiexponentialDecay n)
    (i : PosSupport M) : 0 < (bridgeModel M).rate i := by
  unfold bridgeModel
  exact one_div_pos.mpr (M.hτ i.1)

/-- The decoded left model's rate is the reciprocal of the right lifetime.
    / 解码后的左模型速率是右寿命的倒数。 -/
lemma bridgeModel_rate_eq {n : ℕ} (M : FLTMOM.MultiexponentialDecay n)
    (i : PosSupport M) : (bridgeModel M).rate i = 1 / M.τ i.1 := rfl

/-- The decoded left model's weight is the normalized right amplitude.
    / 解码后的左模型权重是归一化的右振幅。 -/
lemma bridgeModel_w_eq {n : ℕ} (M : FLTMOM.MultiexponentialDecay n)
    (i : PosSupport M) : (bridgeModel M).w i = M.a i.1 / M.totalAmplitude := rfl

/-- The decoded left model's initial value is `1`, matching normalization.
    / 解码后的左模型初值为 `1`，与归一化一致。 -/
lemma bridgeModel_emission_zero {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    AIEHET.emission (bridgeModel M) 0 = 1 :=
  AIEHET.emission_zero (bridgeModel M)

/-- Explicit bridge premise between a left-hand finite heterogeneous model `L`
    on the positive-amplitude support of `M` and the right-hand
    multiexponential model `M`: `L` carries the normalized amplitudes
    `w_i = a_i / A` as weights and the reciprocal lifetimes `λ_i = 1 / τ_i`
    as decay rates.  This is the explicit interface condition used to align
    the two accepted formalizations; it is a definitional/symbol-mapping
    condition, not an extra physical hypothesis.

    / 左侧有限异质模型 `L`（定义在 `M` 的正振幅支撑集上）与右侧多指数模型 `M`
    之间的显式桥前提：`L` 的权重为归一化振幅 `w_i = a_i / A`，衰减速率为
    倒数寿命 `λ_i = 1 / τ_i`。这是对齐两张已接受形式化的显式接口条件；它是
    定义性/符号映射条件，不是额外的物理假设。 -/
def bridgePremise {n : ℕ} (M : FLTMOM.MultiexponentialDecay n)
    (L : AIEHET.DecayModel (PosSupport M)) : Prop :=
  L.w = (fun i : PosSupport M => M.a i.1 / M.totalAmplitude) ∧
  L.rate = (fun i : PosSupport M => 1 / M.τ i.1)

/-- The decoded model satisfies the explicit bridge premise definitionally.
    / 解码模型定义性地满足显式桥前提。 -/
lemma bridgePremise_holds {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) :
    bridgePremise M (bridgeModel M) :=
  ⟨rfl, rfl⟩

/-- Bridge premise unpacking for weights.  / 桥前提的权重解包。 -/
lemma bridgePremise_w {n : ℕ} {M : FLTMOM.MultiexponentialDecay n}
    {L : AIEHET.DecayModel (PosSupport M)} (h : bridgePremise M L) :
    L.w = (fun i : PosSupport M => M.a i.1 / M.totalAmplitude) :=
  h.1

/-- Bridge premise unpacking for rates.  / 桥前提的速率解包。 -/
lemma bridgePremise_rate {n : ℕ} {M : FLTMOM.MultiexponentialDecay n}
    {L : AIEHET.DecayModel (PosSupport M)} (h : bridgePremise M L) :
    L.rate = (fun i : PosSupport M => 1 / M.τ i.1) :=
  h.2

/-- Bundled relation statement between the accepted TH-000255 (AIEHET) and
    TH-000097 (FLTMOM) interfaces for a right-hand multiexponential decay
    model `M`.  Every component is a theorem about the decoded left model
    `bridgeModel M` or a translation of the right-hand quantities into that
    model.

    / 对右侧多指数衰减模型 `M`，打包 TH-000255（AIEHET）与 TH-000097（FLTMOM）
    已接受接口之间的关系陈述。每个合取项都是关于解码左侧模型 `bridgeModel M`
    的定理，或把右侧量翻译到该模型中。 -/
def ResultStatement {n : ℕ} (M : FLTMOM.MultiexponentialDecay n) : Prop :=
  -- 0. The decoded model satisfies the explicit bridge premise.
  bridgePremise M (bridgeModel M) ∧
  -- 1. Normalized trace identity: right intensity = A * left normalized emission.
  (∀ t : ℝ, M.intensity t =
      M.totalAmplitude * AIEHET.emission (bridgeModel M) t) ∧
  -- 2. Normalization of the decoded left emission at t = 0.
  (AIEHET.emission (bridgeModel M) 0 = 1) ∧
  -- 3. Left initial slope identity on the decoded model.
  (AIEHET.initialSlope (bridgeModel M) = -AIEHET.meanRate (bridgeModel M)) ∧
  -- 4. Left initial curvature identity on the decoded model.
  (AIEHET.initialCurvature (bridgeModel M) = AIEHET.secondMoment (bridgeModel M)) ∧
  -- 5. Left mean rate = normalized reciprocal-lifetime first moment.
  (AIEHET.meanRate (bridgeModel M) =
      (∑ i : Fin n, M.a i * (1 / M.τ i)) / M.totalAmplitude) ∧
  -- 6. Left second moment = normalized reciprocal-lifetime second moment.
  (AIEHET.secondMoment (bridgeModel M) =
      (∑ i : Fin n, M.a i * (1 / M.τ i) ^ 2) / M.totalAmplitude) ∧
  -- 7. First integral moment of left emission = right tau_A.
  (∫ t : ℝ in Set.Ioi (0 : ℝ), AIEHET.emission (bridgeModel M) t = M.tauA) ∧
  -- 8. Second integral moment of left emission = secondMoment / A.
  (∫ t : ℝ in Set.Ioi (0 : ℝ), t * AIEHET.emission (bridgeModel M) t =
      M.secondMoment / M.totalAmplitude) ∧
  -- 9. Right tau_I is the ratio of the two integral moments of left emission.
  (M.tauI =
      (∫ t : ℝ in Set.Ioi (0 : ℝ), t * AIEHET.emission (bridgeModel M) t) /
        (∫ t : ℝ in Set.Ioi (0 : ℝ), AIEHET.emission (bridgeModel M) t)) ∧
  -- 10. Nonnegativity of the left curvature invariant on the decoded model.
  (0 ≤ AIEHET.curvatureInvariant (bridgeModel M)) ∧
  -- 11. Strict heterogeneity criteria equivalence.
  (0 < AIEHET.curvatureInvariant (bridgeModel M) ↔ M.tauA < M.tauI) ∧
  -- 12. Equality/vanishing criteria equivalence.
  (AIEHET.curvatureInvariant (bridgeModel M) = 0 ↔ M.tauI = M.tauA) ∧
  -- 13. Strict criterion as distinct lifetimes among positive-amplitude components.
  (0 < AIEHET.curvatureInvariant (bridgeModel M) ↔
      ∃ i j : Fin n, 0 < M.a i ∧ 0 < M.a j ∧ M.τ i ≠ M.τ j) ∧
  -- 14. Strict criterion as negation of the right uniform-lifetime condition.
  (0 < AIEHET.curvatureInvariant (bridgeModel M) ↔ ¬ M.UniformLifetime)

end ChemRelation
