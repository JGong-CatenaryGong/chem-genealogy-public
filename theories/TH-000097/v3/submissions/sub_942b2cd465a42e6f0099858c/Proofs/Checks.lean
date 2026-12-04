import Proofs.Ordering

/-!
  Theory TH-000097 — Multiexponential Decay Lifetime Moments and Ordering
  (多指数衰减的寿命矩与次序关系)
  Proofs.Checks — non-vacuity and nontriviality checks / 非空性与非平凡性检验。

  【中文】本模块给出模型类的具体实例，并检验结论既非空也不退化为恒等式：
  * `twoComponent` — 双组分模型族 $(a_1,a_2;\tau_1,\tau_2)$，及其闭式
    `twoComponent_tauA` / `twoComponent_tauI`；
  * `twoComponentExample` — $a=(1,1)$、$\tau=(1,2)$：$\tau_A=3/2$、$\tau_I=5/3$，
    因此 `twoComponentExample_strict` 给出严格不等号 $\tau_A<\tau_I$；
  * `singleComponent` — 单组分模型族，及其闭式 `singleComponent_tauA` / `singleComponent_tauI`；
  * `singleComponentExample` — $a=(1)$、$\tau=(3)$：$\tau_A=\tau_I=3$，且
    `singleComponentExample_uniform` 表明等号情形确实可实现；
  * `model_nonempty` — 模型类非空。

  [English] This module provides concrete instances of the model class and checks that the
  conclusions are neither vacuous nor degenerate identities:
  * `twoComponent` — the two-component family $(a_1,a_2;\tau_1,\tau_2)$ with its closed forms
    `twoComponent_tauA` / `twoComponent_tauI`;
  * `twoComponentExample` — $a=(1,1)$, $\tau=(1,2)$: $\tau_A=3/2$ and $\tau_I=5/3$, so
    `twoComponentExample_strict` exhibits the strict inequality $\tau_A<\tau_I$;
  * `singleComponent` — the single-component family with its closed forms
    `singleComponent_tauA` / `singleComponent_tauI`;
  * `singleComponentExample` — $a=(1)$, $\tau=(3)$: $\tau_A=\tau_I=3$, and
    `singleComponentExample_uniform` shows that the equality case is realizable;
  * `model_nonempty` — the model class is nonempty.
-/

namespace FLTMOM

open Real MeasureTheory Set MultiexponentialDecay

/-- The two-component decay model with amplitudes `a₁, a₂` and lifetimes `τ₁, τ₂`.
    / 双组分衰减模型：振幅 $a_1,a_2$，寿命 $\tau_1,\tau_2$。 -/
def twoComponent (a₁ a₂ τ₁ τ₂ : ℝ) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hA : 0 < a₁ + a₂) : MultiexponentialDecay 2 where
  a := ![a₁, a₂]
  τ := ![τ₁, τ₂]
  ha := by intro i; fin_cases i <;> simp [ha₁, ha₂]
  hτ := by intro i; fin_cases i <;> simp [hτ₁, hτ₂]
  hA := by simp [Fin.sum_univ_two]; exact hA

/-- Closed form of `τ_A` for the two-component family.
    / 双组分族的 $\tau_A$ 闭式。 -/
theorem twoComponent_tauA {a₁ a₂ τ₁ τ₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) (hA : 0 < a₁ + a₂) :
    (twoComponent a₁ a₂ τ₁ τ₂ ha₁ ha₂ hτ₁ hτ₂ hA).tauA = (a₁ * τ₁ + a₂ * τ₂) / (a₁ + a₂) := by
  unfold tauA firstMoment totalAmplitude
  simp [twoComponent, Fin.sum_univ_two]

/-- Closed form of `τ_I` for the two-component family.
    / 双组分族的 $\tau_I$ 闭式。 -/
theorem twoComponent_tauI {a₁ a₂ τ₁ τ₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hτ₁ : 0 < τ₁)
    (hτ₂ : 0 < τ₂) (hA : 0 < a₁ + a₂) :
    (twoComponent a₁ a₂ τ₁ τ₂ ha₁ ha₂ hτ₁ hτ₂ hA).tauI =
      (a₁ * τ₁ ^ 2 + a₂ * τ₂ ^ 2) / (a₁ * τ₁ + a₂ * τ₂) := by
  rw [(twoComponent a₁ a₂ τ₁ τ₂ ha₁ ha₂ hτ₁ hτ₂ hA).tauI_eq_closed_form]
  unfold secondMoment firstMoment
  simp [twoComponent, Fin.sum_univ_two]

/-- A concrete two-component decay: `a = (1, 1)`, `τ = (1, 2)`.
    / 一个具体的双组分衰减：$a=(1,1)$、$\tau=(1,2)$。 -/
def twoComponentExample : MultiexponentialDecay 2 :=
  twoComponent 1 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For `twoComponentExample`, `τ_A = 3 / 2`.
    / 对 `twoComponentExample`，$\tau_A=3/2$。 -/
theorem twoComponentExample_tauA : twoComponentExample.tauA = 3 / 2 := by
  unfold twoComponentExample
  rw [twoComponent_tauA]
  norm_num

/-- For `twoComponentExample`, `τ_I = 5 / 3`.
    / 对 `twoComponentExample`，$\tau_I=5/3$。 -/
theorem twoComponentExample_tauI : twoComponentExample.tauI = 5 / 3 := by
  unfold twoComponentExample
  rw [twoComponent_tauI]
  norm_num

/-- The ordering of the card can be strict: for `twoComponentExample`, `τ_A < τ_I`.
    / 卡片的次序关系可以取严格不等号：对 `twoComponentExample`，$\tau_A<\tau_I$。 -/
theorem twoComponentExample_strict : twoComponentExample.tauA < twoComponentExample.tauI := by
  rw [twoComponentExample_tauA, twoComponentExample_tauI]
  norm_num

/-- The single-component decay model with amplitude `a₁` and lifetime `τ₁`.
    / 单组分衰减模型：振幅 $a_1$，寿命 $\tau_1$。 -/
def singleComponent (a₁ τ₁ : ℝ) (ha₁ : 0 ≤ a₁) (hτ₁ : 0 < τ₁) (hA : 0 < a₁) :
    MultiexponentialDecay 1 where
  a := ![a₁]
  τ := ![τ₁]
  ha := by intro i; fin_cases i; simp [ha₁]
  hτ := by intro i; fin_cases i; simp [hτ₁]
  hA := by simp; exact hA

/-- Closed form of `τ_A` for the single-component family: `τ_A = τ₁`.
    / 单组分族的 $\tau_A$ 闭式：$\tau_A=\tau_1$。 -/
theorem singleComponent_tauA {a₁ τ₁ : ℝ} (ha₁ : 0 ≤ a₁) (hτ₁ : 0 < τ₁) (hA : 0 < a₁) :
    (singleComponent a₁ τ₁ ha₁ hτ₁ hA).tauA = τ₁ := by
  unfold tauA firstMoment totalAmplitude
  simp [singleComponent]
  have ha₁0 : a₁ ≠ 0 := ne_of_gt hA
  field_simp

/-- Closed form of `τ_I` for the single-component family: `τ_I = τ₁`.
    / 单组分族的 $\tau_I$ 闭式：$\tau_I=\tau_1$。 -/
theorem singleComponent_tauI {a₁ τ₁ : ℝ} (ha₁ : 0 ≤ a₁) (hτ₁ : 0 < τ₁) (hA : 0 < a₁) :
    (singleComponent a₁ τ₁ ha₁ hτ₁ hA).tauI = τ₁ := by
  rw [(singleComponent a₁ τ₁ ha₁ hτ₁ hA).tauI_eq_closed_form]
  unfold secondMoment firstMoment
  simp [singleComponent]
  have hτ₁0 : τ₁ ≠ 0 := ne_of_gt hτ₁
  have ha₁0 : a₁ ≠ 0 := ne_of_gt hA
  field_simp

/-- A concrete single-component decay: `a = (1)`, `τ = (3)`.
    / 一个具体的单组分衰减：$a=(1)$、$\tau=(3)$。 -/
def singleComponentExample : MultiexponentialDecay 1 :=
  singleComponent 1 3 (by norm_num) (by norm_num) (by norm_num)

theorem singleComponentExample_tauA : singleComponentExample.tauA = 3 := by
  unfold singleComponentExample
  rw [singleComponent_tauA]

theorem singleComponentExample_tauI : singleComponentExample.tauI = 3 := by
  unfold singleComponentExample
  rw [singleComponent_tauI]

/-- The equality case of the card is realizable: `τ_I = τ_A` for `singleComponentExample`.
    / 卡片的等号情形可以实现：对 `singleComponentExample`，$\tau_I=\tau_A$。 -/
theorem singleComponentExample_eq : singleComponentExample.tauI = singleComponentExample.tauA := by
  rw [singleComponentExample_tauI, singleComponentExample_tauA]

/-- Every single-component model satisfies `UniformLifetime`.
    / 每个单组分模型都满足 `UniformLifetime`。 -/
theorem singleComponent_uniform {a₁ τ₁ : ℝ} (ha₁ : 0 ≤ a₁) (hτ₁ : 0 < τ₁) (hA : 0 < a₁) :
    (singleComponent a₁ τ₁ ha₁ hτ₁ hA).UniformLifetime := by
  intro i j _ _
  rw [Subsingleton.elim i j]

/-- The model class is nonempty. / 模型类非空。 -/
theorem model_nonempty : Nonempty (MultiexponentialDecay 2) := ⟨twoComponentExample⟩

end FLTMOM
