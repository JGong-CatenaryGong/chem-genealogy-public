/-
  ChemLean relation — TH-000233 (Structural Identifiability of an Ordered
  Two-Exponential Fluorescence Decay) vs TH-000097 (Multiexponential Decay
  Lifetime Moments and Ordering).

  Bridge layer / 桥接层.

  [English] The left theory works with the ordered two-exponential parameters
  `(a_f, a_s, λ_f, λ_s)` and the ideal trace
  `I(t) = a_f e^{-λ_f t} + a_s e^{-λ_s t}`.  The right theory works with a finite
  multiexponential decay with amplitudes `a_i` and lifetimes `τ_i`.  On the
  intersection we identify the left parameters with the two-component right model
  by `a = (a_f, a_s)`, `τ = (1/λ_f, 1/λ_s)`; this is a definitional rate–lifetime
  dictionary, and the induced trace identity is proved as
  `ChemRelation.toDecay_intensity`.  The left class is a strict subclass of the
  right model: it has exactly two components, strictly positive amplitudes and
  distinct lifetimes.

  [中文] 左工件使用有序双指数参数 `(a_f, a_s, λ_f, λ_s)` 与理想轨迹
  `I(t) = a_f e^{-λ_f t} + a_s e^{-λ_s t}`；右工件使用有限多指数衰减的振幅 `a_i`
  与寿命 `τ_i`。在交集上，把左参数识别为右工件的二组分模型：`a = (a_f, a_s)`、
  `τ = (1/λ_f, 1/λ_s)`。这是定义性的速率–寿命字典，诱导的轨迹恒等式由
  `ChemRelation.toDecay_intensity` 证明。左模型类是右模型类的真子类：它恰好有两个
  组分、振幅严格为正、寿命互异。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open DECAYID

noncomputable section

/-- **Symbol mapping.**  Map an admissible left ordered two-exponential
representation to the right-hand two-component finite multiexponential decay,
with amplitudes `(a_f, a_s)` and lifetimes `(1/λ_f, 1/λ_s)`.

  **符号映射。** 把可容许的左有序双指数表示映到右工件的二组分有限多指数衰减，
  振幅为 `(a_f, a_s)`，寿命为 `(1/λ_f, 1/λ_s)`。 -/
def toDecay (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    FLTMOM.MultiexponentialDecay 2 :=
  FLTMOM.twoComponent p.af p.as (1 / p.lf) (1 / p.ls)
    hp.1.le hp.2.1.le
    (one_div_pos.mpr (by linarith [hp.2.2.1, hp.2.2.2]))
    (one_div_pos.mpr hp.2.2.1)
    (by linarith [hp.1, hp.2.1])

/-- **Left A3 as a named premise.**  Two admissible left representations agree on
the complete noiseless trace for every `t ≥ 0`; this is inherited from the left
interface assumption A3 and is retained as an explicit hypothesis in the relation.

  **左 A3 的命名前提。** 两个可容许左表示在全部 `t ≥ 0` 上给出同一完整无噪声轨迹；
  它继承自左接口假设 A3，并在关系中作为显式假设保留。 -/
def traceAgreement (p q : DECAYID.TwoExp) : Prop :=
  ∀ t : ℝ, 0 ≤ t → DECAYID.trace p t = DECAYID.trace q t

/-- Under the symbol mapping, the left trace equals the right intensity at every
time `t`.

  **轨迹恒等式（逐点）。** 符号映射下左轨迹在每一时刻都等于右强度。 -/
theorem toDecay_intensity_point (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) (t : ℝ) :
    (toDecay p hp).intensity t = DECAYID.trace p t := by
  simp [toDecay, FLTMOM.twoComponent, FLTMOM.MultiexponentialDecay.intensity,
    DECAYID.trace, Fin.sum_univ_two, mul_comm]

/-- Under the symbol mapping, the left trace equals the right intensity as a
function identity.

  **轨迹恒等式。** 符号映射下左轨迹与右强度作为函数恒等。 -/
theorem toDecay_intensity (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    (toDecay p hp).intensity = DECAYID.trace p :=
  funext (toDecay_intensity_point p hp)

/-- **Bridge premise (trace identity).**  Under the symbol mapping, the left
ideal trace is exactly the right model's intensity for every real time `t`.

  **桥前提（轨迹恒等式）。** 在符号映射下，左工件的理想轨迹对每个实数时刻 `t` 都
  恰好等于右工件的强度。 -/
def bridgePremise (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) : Prop :=
  ∀ t : ℝ, (toDecay p hp).intensity t = DECAYID.trace p t

/-- The trace bridge is proved, not assumed. / 轨迹桥是可证明的，不作为假设保留。 -/
theorem bridgePremise_holds (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    bridgePremise p hp :=
  toDecay_intensity_point p hp


/-- The left amplitude-weighted mean lifetime evaluated through the bridge, i.e.
the right-hand `τ_A` of the image model.

  通过桥解释的左振幅加权平均寿命，即像模型的右 `τ_A`。 -/
def mapTauA (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) : ℝ :=
  (toDecay p hp).tauA

/-- The integrated-intensity-weighted mean lifetime evaluated through the bridge,
i.e. the right-hand `τ_I` of the image model.

  通过桥解释的积分强度加权平均寿命，即像模型的右 `τ_I`。 -/
def mapTauI (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) : ℝ :=
  (toDecay p hp).tauI

/-- Closed form of the mapped amplitude-weighted mean lifetime.

  映射后的振幅加权平均寿命的闭式。 -/
theorem mapTauA_eq (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    mapTauA p hp = (p.af * (1 / p.lf) + p.as * (1 / p.ls)) / (p.af + p.as) := by
  unfold mapTauA toDecay
  rw [FLTMOM.twoComponent_tauA]

/-- Closed form of the mapped integrated-intensity-weighted mean lifetime.

  映射后的积分强度加权平均寿命的闭式。 -/
theorem mapTauI_eq (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    mapTauI p hp =
      (p.af * (1 / p.lf) ^ 2 + p.as * (1 / p.ls) ^ 2) /
        (p.af * (1 / p.lf) + p.as * (1 / p.ls)) := by
  unfold mapTauI toDecay
  rw [FLTMOM.twoComponent_tauI]

/-- The image model is not uniform-lifetime: the two amplitudes are positive and
the two lifetimes `1/λ_f`, `1/λ_s` are distinct because `λ_f > λ_s > 0`.

  像模型不满足 UniformLifetime：两个振幅为正，且由于 `λ_f > λ_s > 0`，寿命
  `1/λ_f` 与 `1/λ_s` 互异。 -/
theorem toDecay_not_uniform (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    ¬ (toDecay p hp).UniformLifetime := by
  intro huniform
  have h0 : (toDecay p hp).a 0 > 0 := by
    simp [toDecay, FLTMOM.twoComponent, hp.1]
  have h1 : (toDecay p hp).a 1 > 0 := by
    simp [toDecay, FLTMOM.twoComponent, hp.2.1]
  have hτ : (toDecay p hp).τ 0 = (toDecay p hp).τ 1 := huniform 0 1 h0 h1
  have hτ' : 1 / p.lf = 1 / p.ls := by
    simpa [toDecay, FLTMOM.twoComponent] using hτ
  have hinv : (1 / p.lf)⁻¹ = (1 / p.ls)⁻¹ := congrArg (fun x : ℝ => x⁻¹) hτ'
  have hlf : p.lf ≠ 0 := ne_of_gt (by linarith [hp.2.2.1, hp.2.2.2])
  have hls : p.ls ≠ 0 := ne_of_gt hp.2.2.1
  have hEq : p.lf = p.ls := by
    simpa [inv_div] using hinv
  exact (ne_of_gt hp.2.2.2) hEq

end

end ChemRelation
