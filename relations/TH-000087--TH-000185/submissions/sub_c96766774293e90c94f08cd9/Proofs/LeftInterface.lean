import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
Interface copy of left theory TH-000087 (version 3, submission sub_04525a6ce697185b75ba959f).
Declarations and signatures are unchanged.
-/
/-
  Theory TH-000087 — Franck–Condon factors and the Huang–Rhys Poisson distribution
  Definitions module.

  The theory card states that, for two harmonic potential-energy surfaces with the
  same mass `m` and angular frequency `ω` whose equilibria are displaced by `Δq`,
  the vibrational overlap intensities out of the initial vibrational ground state
  are the Poisson weights

      P_v = |⟨v'|0⟩|² = e^{-S} S^v / v!,      v = 0, 1, 2, …

  with the Huang–Rhys factor `S = λ/(ħω) = m ω (Δq)²/(2ħ)`, `λ` the
  reorganization energy.  The card then asserts the sum rule `∑_v P_v = 1`,
  the mean `∑_v v P_v = S`, the variance `∑_v (v - S)² P_v = S`, and the
  generating function `∑_v P_v z^v = e^{S (z-1)}`.

  This module fixes the vocabulary of the artifact:

  * `FCPOIS.fcIntensity` — the Franck–Condon intensity `P_v` as a function of the
    dimensionless Huang–Rhys factor `S` and the final vibrational quantum number
    `v`.  The card *gives* this Poisson form; the overlap integral
    `⟨v'|0⟩ = e^{-S/2} S^{v/2}/√(v!)` of two displaced equal-frequency harmonic
    oscillators is recorded as a `premise_gap` rather than re-derived here.
  * `FCPOIS.huangRhysFromGeometry` and `FCPOIS.huangRhysFromReorganization` —
    the two displayed definitions of `S` in the card.
  * `FCPOIS.reducedPlanck` — `ħ = h/(2π)` built on the shared kernel interface
    `ChemLean.Kernel.PhysicalConstants`.
  * `FCPOIS.DisplacedEqualFrequencyModel` — the displaced, equal-frequency,
    single-mode (no mode mixing, no Dushinsky rotation) model, carrying mass,
    frequency and displacement positivity as ordinary structure fields together
    with the projections and instantiation lemmas required by the discipline.
  * `FCPOIS.poissonSumRuleStatement`, … — nothing here; the assertions live in
    `Statements.lean`.

  理论卡 TH-000087 —— Franck–Condon 因子与 Huang–Rhys Poisson 分布，定义模块。

  卡片断言：两个质量 `m`、角频率 `ω` 相同而平衡位置相差 `Δq` 的谐振势能面，
  从初始振动基态出发的振动重叠强度是 Poisson 权重 `P_v = e^{-S} S^v / v!`，
  其中 Huang–Rhys 因子 `S = λ/(ħω) = m ω (Δq)²/(2ħ)`，`λ` 为重组能。
  卡片进一步给出求和定则 `∑_v P_v = 1`、均值 `∑_v v P_v = S`、
  方差 `∑_v (v - S)² P_v = S` 与生成函数 `∑_v P_v z^v = e^{S(z-1)}`。

  本模块固定工件所用的词汇：`FCPOIS.fcIntensity`（作为 `S` 与 `v` 的函数的
  Franck–Condon 强度）、`FCPOIS.huangRhysFromGeometry` 与
  `FCPOIS.huangRhysFromReorganization`（卡片显示的两个 `S` 定义）、
  `FCPOIS.reducedPlanck`（基于共享 kernel 接口
  `ChemLean.Kernel.PhysicalConstants` 的 `ħ = h/(2π)`），以及
  `FCPOIS.DisplacedEqualFrequencyModel`（等频、单模、纯位移的模型，质量、
  频率与位移的正性作为普通结构字段，并配以纪律要求的投影与实例化定理）。
-/

namespace FCPOIS

open scoped BigOperators
open ChemLean.Kernel

noncomputable section

/-! ### The Poisson form of the Franck–Condon intensities -/

/-- Franck–Condon intensity `P_v = e^{-S} S^v / v!` out of the initial vibrational
    ground state, as a function of the dimensionless Huang–Rhys factor `S` and the
    final vibrational quantum number `v`.  `P_v` is the squared vibrational overlap
    `|⟨v'|0⟩|²`. -/
def fcIntensity (S : ℝ) (v : ℕ) : ℝ :=
  Real.exp (-S) * (S ^ v / (v.factorial : ℝ))

/-- The card's first display of the Huang–Rhys factor:
    `S = m ω (Δq)² / (2 ħ)`, with `m` the (common) mass, `ω` the (common) angular
    frequency, `Δq` the equilibrium displacement and `ħ` the reduced Planck
    constant. -/
def huangRhysFromGeometry (m ω Δq hbar : ℝ) : ℝ :=
  m * ω * Δq ^ 2 / (2 * hbar)

/-- The card's second display of the Huang–Rhys factor: `S = λ / (ħ ω)`, with `λ`
    the reorganization energy. -/
def huangRhysFromReorganization (lambda hbarOmega : ℝ) : ℝ :=
  lambda / hbarOmega

/-- Reduced Planck constant `ħ = h / (2π)` built on the shared kernel interface
    `ChemLean.Kernel.PhysicalConstants`, whose field `h` is the Planck constant. -/
def reducedPlanck (C : PhysicalConstants) : ℝ :=
  C.h / (2 * Real.pi)

theorem reducedPlanck_pos (C : PhysicalConstants) : 0 < reducedPlanck C := by
  unfold reducedPlanck
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  exact div_pos C.h_pos hp

theorem reducedPlanck_ne_zero (C : PhysicalConstants) : reducedPlanck C ≠ 0 :=
  ne_of_gt (reducedPlanck_pos C)

/-! ### The displaced, equal-frequency harmonic model -/

/-- Displaced, equal-frequency harmonic vibronic model.

    Both potential-energy surfaces share the mass `m` and the angular frequency `ω`
    (equal frequencies, no mode mixing, no Dushinsky rotation); only the equilibrium
    position is displaced by `Δq`.  The card's model class is exactly
    "displaced equal-frequency harmonic vibronic model", so the structure carries
    the mass and frequency positivity as ordinary fields.  The Planck constant is
    taken from the shared kernel interface `ChemLean.Kernel.PhysicalConstants`.

    等频、纯位移的谐振振动电子模型：两个势能面共享质量 `m` 与角频率 `ω`
    （等频、无模式混合、无 Dushinsky 转动），仅平衡位置相差 `Δq`。
    质量与频率的正性作为普通结构字段；Planck 常数取自共享 kernel 接口
    `ChemLean.Kernel.PhysicalConstants`。 -/
structure DisplacedEqualFrequencyModel where
  /-- Shared kernel physical constants (in particular the Planck constant). -/
  consts : PhysicalConstants
  /-- Common mass `m` of the two surfaces. -/
  m : ℝ
  /-- Common angular frequency `ω` of the two surfaces. -/
  ω : ℝ
  /-- Displacement `Δq` between the two equilibrium positions. -/
  Δq : ℝ
  mass_pos : 0 < m
  omega_pos : 0 < ω

namespace DisplacedEqualFrequencyModel

variable (M : DisplacedEqualFrequencyModel)

/-- Reduced Planck constant `ħ = h/(2π)` of the model, inherited from the kernel
    physical constants. -/
def hbar : ℝ := reducedPlanck M.consts

theorem hbar_pos : 0 < M.hbar := reducedPlanck_pos M.consts

theorem hbar_ne_zero : M.hbar ≠ 0 := ne_of_gt M.hbar_pos

/-- Dimensionless displacement (Huang–Rhys factor) `S = m ω (Δq)²/(2ħ)`. -/
def S : ℝ := M.m * M.ω * M.Δq ^ 2 / (2 * M.hbar)

/-- `S` is the card's geometric display `huangRhysFromGeometry`. -/
theorem S_eq_geometry : M.S = huangRhysFromGeometry M.m M.ω M.Δq M.hbar := rfl

/-- Reorganization energy of the displaced oscillator, `λ = m ω² (Δq)² / 2`. -/
def reorganizationEnergy : ℝ := M.m * M.ω ^ 2 * M.Δq ^ 2 / 2

/-- The card's equality `S = λ/(ħω) = m ω (Δq)²/(2ħ)`: with the reorganization
    energy `λ = m ω² (Δq)²/2` the two displayed formulas for `S` agree. -/
theorem S_eq_lambda_div : M.S = M.reorganizationEnergy / (M.hbar * M.ω) := by
  unfold S reorganizationEnergy
  have hm : M.hbar ≠ 0 := M.hbar_ne_zero
  have hw : M.ω ≠ 0 := ne_of_gt M.omega_pos
  field_simp

/-- The reorganization energy is nonnegative. -/
theorem reorganizationEnergy_nonneg : 0 ≤ M.reorganizationEnergy := by
  have hm : 0 < M.m := M.mass_pos
  have hw : 0 < M.ω := M.omega_pos
  unfold reorganizationEnergy
  positivity

/-- The Huang–Rhys factor is nonnegative; it is the mean vibrational excitation
    of the Poisson distribution proved in `Statements.lean`. -/
theorem S_nonneg : 0 ≤ M.S := by
  have hm : 0 < M.m := M.mass_pos
  have hw : 0 < M.ω := M.omega_pos
  have hh : 0 < M.hbar := M.hbar_pos
  unfold S
  positivity

/-- With no displacement the Huang–Rhys factor vanishes. -/
theorem S_eq_zero_iff : M.S = 0 ↔ M.Δq = 0 := by
  have hS : M.S = (M.m * M.ω / (2 * M.hbar)) * M.Δq ^ 2 := by
    unfold S
    ring
  have hc : M.m * M.ω / (2 * M.hbar) ≠ 0 := by
    have hm : 0 < M.m := M.mass_pos
    have hw : 0 < M.ω := M.omega_pos
    have hh : 0 < M.hbar := M.hbar_pos
    have : 0 < M.m * M.ω / (2 * M.hbar) := by positivity
    exact ne_of_gt this
  rw [hS]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hc
    · have h2 : M.Δq * M.Δq = 0 := by simpa [pow_two] using h
      exact (mul_eq_zero.mp h2).elim id id
  · intro h
    rw [h]
    ring

/-- The Franck–Condon intensity of the model, `P_v = e^{-S} S^v / v!` with the
    Huang–Rhys factor `S` of the model. -/
def intensity (v : ℕ) : ℝ := fcIntensity M.S v

/-- The model's intensity is the Poisson weight of its Huang–Rhys factor. -/
theorem intensity_eq (v : ℕ) : M.intensity v = fcIntensity M.S v := rfl

end DisplacedEqualFrequencyModel

end

end FCPOIS

/-
  Theory TH-000087 — Franck–Condon factors and the Huang–Rhys Poisson distribution
  Proofs module (auxiliary series lemmas).

  The Franck–Condon intensities of the card,

      P_v = e^{-S} S^v / v!,

  form a probability distribution on the final vibrational quantum number
  `v : ℕ`.  This module establishes the analytic core needed by
  `Statements.lean`:

  * `FCPOIS.hasSum_exp_series` — the exponential series `∑ x^n/n! = e^x`
    (read off from `NormedSpace.exp_eq_tsum_div` and
    `Real.summable_pow_div_factorial` of mathlib).
  * `FCPOIS.hasSum_fcIntensity` — the normalization `∑_v P_v = 1`.
  * `FCPOIS.hasSum_fcIntensity_mul_pow` — the generating function
    `∑_v P_v z^v = e^{S(z-1)}`.
  * `FCPOIS.fcIntensity_succ_mul` and `FCPOIS.fcIntensity_two_succ_mul` — the
    shift identities `(v+1) P_{v+1} = S P_v` and
    `(v+2)(v+1) P_{v+2} = S² P_v` that turn the factorial denominators into the
    falling-factorial moments.
  * `FCPOIS.hasSum_fcIntensity_mean`, `..._factorialMoment`,
    `..._secondMoment`, `..._variance` — the HasSum forms of `∑ v P_v = S`,
    `∑ v(v-1) P_v = S²`, `∑ v² P_v = S² + S` and `∑ (v-S)² P_v = S`.

  All results hold for an arbitrary real `S`; the probability interpretation
  (`0 ≤ P_v ≤ 1`) additionally assumes `0 ≤ S` and is stated in
  `Statements.lean`.

  理论卡 TH-000087 —— Franck–Condon 因子与 Huang–Rhys Poisson 分布，证明模块
  （级数辅助引理）。本模块给出 `Statements.lean` 所需的解析核心：指数级数、
  归一化 `∑_v P_v = 1`、生成函数 `∑_v P_v z^v = e^{S(z-1)}`、位移恒等式
  `(v+1) P_{v+1} = S P_v` 与 `(v+2)(v+1) P_{v+2} = S² P_v`，以及
  `∑ v P_v = S`、`∑ v(v-1) P_v = S²`、`∑ v² P_v = S² + S`、
  `∑ (v-S)² P_v = S` 的 HasSum 形式。所有结论对任意实数 `S` 成立；概率解释
  （`0 ≤ P_v ≤ 1`）额外要求 `0 ≤ S`，在 `Statements.lean` 中给出。
-/

namespace FCPOIS

open scoped BigOperators

noncomputable section

/-! ### The exponential series -/

/-- The exponential series: `∑_{n} x^n / n! = e^x` for real `x`.
    指数级数：对实数 `x` 有 `∑_{n} x^n / n! = e^x`。 -/
theorem hasSum_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

/-! ### Normalization and generating function -/

/-- The Franck–Condon intensities sum to one: `∑_v P_v = 1`, the card's sum rule
    in `HasSum` form.  This is the card's `∑_{v=0}^∞ P_v = 1`.
    Franck–Condon 强度归一：`∑_v P_v = 1`，即卡片求和定则的 `HasSum` 形式。 -/
theorem hasSum_fcIntensity (S : ℝ) : HasSum (fcIntensity S) 1 := by
  have h := (hasSum_exp_series S).mul_left (Real.exp (-S))
  have hv : Real.exp (-S) * Real.exp S = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rwa [hv] at h

/-- The generating function of the Franck–Condon intensities:
    `∑_v P_v z^v = e^{S(z-1)}` for every real `z` and `S`, the card's
    `∑_v P_v z^v = e^{S(z-1)}`.
    Franck–Condon 强度的生成函数：对任意实数 `z`、`S` 有
    `∑_v P_v z^v = e^{S(z-1)}`。 -/
theorem hasSum_fcIntensity_mul_pow (S z : ℝ) :
    HasSum (fun v : ℕ => fcIntensity S v * z ^ v) (Real.exp (S * (z - 1))) := by
  have h := (hasSum_exp_series (S * z)).mul_left (Real.exp (-S))
  have hfun : (fun v : ℕ => fcIntensity S v * z ^ v)
      = fun v : ℕ => Real.exp (-S) * ((S * z) ^ v / (v.factorial : ℝ)) := by
    funext v
    rw [fcIntensity, mul_pow]
    have hf : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero v
    field_simp
  have hval : Real.exp (-S) * Real.exp (S * z) = Real.exp (S * (z - 1)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hval] at h
  rw [hfun]
  exact h

/-! ### Shift identities for the factorial denominator -/

/-- Shift identity `(v+1) P_{v+1} = S P_v`: multiplying the intensity at `v+1` by
    the quantum number `v+1` cancels the extra factorial factor.
    位移恒等式 `(v+1) P_{v+1} = S P_v`：把 `v+1` 处的强度乘以量子数 `v+1`
    恰好消去多出的阶乘因子。 -/
theorem fcIntensity_succ_mul (S : ℝ) (v : ℕ) :
    ((v + 1 : ℕ) : ℝ) * fcIntensity S (v + 1) = S * fcIntensity S v := by
  rw [fcIntensity, fcIntensity, Nat.factorial_succ]
  have h1 : ((v : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero v
  push_cast
  field_simp
  rw [pow_succ]
  ring

/-- Two-step shift identity `(v+2)(v+1) P_{v+2} = S² P_v`, the falling-factorial
    form of the second moment.
    两步位移恒等式 `(v+2)(v+1) P_{v+2} = S² P_v`，即第二阶乘矩的下降阶乘形式。 -/
theorem fcIntensity_two_succ_mul (S : ℝ) (v : ℕ) :
    ((v + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) * fcIntensity S (v + 2) = S ^ 2 * fcIntensity S v := by
  rw [fcIntensity, fcIntensity, Nat.factorial_succ (v + 1), Nat.factorial_succ v]
  have h1 : ((v : ℝ) + 2) ≠ 0 := by positivity
  have h2 : ((v : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero v
  push_cast
  field_simp
  rw [pow_add]
  ring

/-! ### The moments -/

/-- The mean vibrational excitation equals the Huang–Rhys factor:
    `∑_v v P_v = S`, the card's `∑_v v P_v = S`.
    平均振动激发数等于 Huang–Rhys 因子：`∑_v v P_v = S`。 -/
theorem hasSum_fcIntensity_mean (S : ℝ) :
    HasSum (fun v : ℕ => (v : ℝ) * fcIntensity S v) S := by
  have hshift : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * fcIntensity S (n + 1)) S := by
    have h : HasSum (fun n : ℕ => S * fcIntensity S n) (S * 1) :=
      (hasSum_fcIntensity S).mul_left S
    rw [mul_one] at h
    have hfun : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * fcIntensity S (n + 1))
        = fun n : ℕ => S * fcIntensity S n := by
      funext n
      exact fcIntensity_succ_mul S n
    rw [hfun]
    exact h
  have h := (hasSum_nat_add_iff (f := fun v : ℕ => (v : ℝ) * fcIntensity S v) 1).mp hshift
  simpa using h

/-- The falling-factorial moment: `∑_v v (v-1) P_v = S²`.
    下降阶乘矩：`∑_v v (v-1) P_v = S²`。 -/
theorem hasSum_fcIntensity_factorialMoment (S : ℝ) :
    HasSum (fun v : ℕ => ((v : ℝ) * ((v : ℝ) - 1)) * fcIntensity S v) (S ^ 2) := by
  have hshift : HasSum
      (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * fcIntensity S (n + 2))
      (S ^ 2) := by
    have h : HasSum (fun n : ℕ => S ^ 2 * fcIntensity S n) (S ^ 2 * 1) :=
      (hasSum_fcIntensity S).mul_left (S ^ 2)
    rw [mul_one] at h
    have hfun : (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * fcIntensity S (n + 2))
        = fun n : ℕ => S ^ 2 * fcIntensity S n := by
      funext n
      rw [← fcIntensity_two_succ_mul S n]
      push_cast
      ring
    rw [hfun]
    exact h
  have h := (hasSum_nat_add_iff
    (f := fun v : ℕ => ((v : ℝ) * ((v : ℝ) - 1)) * fcIntensity S v) 2).mp hshift
  have hsum : (∑ i ∈ Finset.range 2, ((i : ℝ) * ((i : ℝ) - 1)) * fcIntensity S i) = 0 := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h
  simpa using h

/-- The second moment: `∑_v v² P_v = S² + S`.
    二阶矩：`∑_v v² P_v = S² + S`。 -/
theorem hasSum_fcIntensity_secondMoment (S : ℝ) :
    HasSum (fun v : ℕ => (v : ℝ) ^ 2 * fcIntensity S v) (S ^ 2 + S) := by
  have h := (hasSum_fcIntensity_factorialMoment S).add (hasSum_fcIntensity_mean S)
  have hfun : (fun v : ℕ => (v : ℝ) ^ 2 * fcIntensity S v)
      = fun v : ℕ => ((v : ℝ) * ((v : ℝ) - 1)) * fcIntensity S v + (v : ℝ) * fcIntensity S v := by
    funext v
    ring
  rw [hfun]
  exact h

/-- The variance equals the Huang–Rhys factor:
    `∑_v (v - S)² P_v = S`, so the variance and the mean of the Franck–Condon
    intensities coincide (Fano factor one, the Poisson signature).
    方差等于 Huang–Rhys 因子：`∑_v (v - S)² P_v = S`，即 Franck–Condon 强度的
    方差与均值相等（Fano 因子为一，Poisson 分布的特征）。 -/
theorem hasSum_fcIntensity_variance (S : ℝ) :
    HasSum (fun v : ℕ => ((v : ℝ) - S) ^ 2 * fcIntensity S v) S := by
  have h2 := hasSum_fcIntensity_secondMoment S
  have h1 := (hasSum_fcIntensity_mean S).mul_left (2 * S)
  have h0 := (hasSum_fcIntensity S).mul_left (S ^ 2)
  have h := (h2.sub h1).add h0
  have hval : (S ^ 2 + S) - 2 * S * S + S ^ 2 * 1 = S := by ring
  rw [hval] at h
  have hfun : (fun v : ℕ => ((v : ℝ) - S) ^ 2 * fcIntensity S v)
      = fun v : ℕ =>
          ((v : ℝ) ^ 2 * fcIntensity S v - (2 * S) * ((v : ℝ) * fcIntensity S v))
            + S ^ 2 * fcIntensity S v := by
    funext v
    ring
  rw [hfun]
  exact h

end

end FCPOIS

/-
  Theory TH-000087 — Franck–Condon factors and the Huang–Rhys Poisson distribution
  Statements module (the card's assertions).

  This module states the four identities of the theory card for the
  Franck–Condon intensities `P_v = e^{-S} S^v / v!` of a displaced,
  equal-frequency harmonic model:

  * `FCPOIS.fcIntensity_tsum_sum` — the exact sum rule `∑_v P_v = 1`;
  * `FCPOIS.fcIntensity_generating` — the generating function
    `∑_v P_v z^v = e^{S(z-1)}`;
  * `FCPOIS.fcIntensity_tsum_mean` — the mean `∑_v v P_v = S`;
  * `FCPOIS.fcIntensity_tsum_variance` — the variance `∑_v (v-S)² P_v = S`.

  It also records the probability interpretation (`0 ≤ P_v ≤ 1` for `0 ≤ S`), the
  consequence `FCPOIS.fcIntensity_variance_eq_mean` that the variance equals the
  mean (Fano factor one, the Poisson signature), the instantiation of every
  identity on the bundled model `FCPOIS.DisplacedEqualFrequencyModel`, and
  concrete non-triviality witnesses.

  理论卡 TH-000087 —— Franck–Condon 因子与 Huang–Rhys Poisson 分布，陈述模块。
  本模块对等频、纯位移谐振模型的 Franck–Condon 强度 `P_v = e^{-S} S^v / v!`
  陈述卡片的四个恒等式：精确求和定则 `∑_v P_v = 1`、生成函数
  `∑_v P_v z^v = e^{S(z-1)}`、均值 `∑_v v P_v = S` 与方差
  `∑_v (v-S)² P_v = S`；并给出概率解释（`0 ≤ S` 时 `0 ≤ P_v ≤ 1`）、
  “方差等于均值”（Fano 因子为一，Poisson 特征）这一推论、在打包模型
  `FCPOIS.DisplacedEqualFrequencyModel` 上对各恒等式的实例化，以及具体的
  非平凡性见证。
-/

namespace FCPOIS

open scoped BigOperators

noncomputable section

/-! ### The four identities of the card -/

/-- **The exact sum rule.**  The Franck–Condon intensities form a normalized
    distribution: `∑_{v=0}^∞ P_v = 1`.
    **精确求和定则。** Franck–Condon 强度构成归一化分布：`∑_{v=0}^∞ P_v = 1`。 -/
theorem fcIntensity_tsum_sum (S : ℝ) : ∑' v : ℕ, fcIntensity S v = 1 :=
  (hasSum_fcIntensity S).tsum_eq

/-- **The generating function.**  `∑_v P_v z^v = e^{S(z-1)}` for every real `z`.
    **生成函数。** 对任意实数 `z` 有 `∑_v P_v z^v = e^{S(z-1)}`。 -/
theorem fcIntensity_generating (S z : ℝ) :
    ∑' v : ℕ, fcIntensity S v * z ^ v = Real.exp (S * (z - 1)) :=
  (hasSum_fcIntensity_mul_pow S z).tsum_eq

/-- **The mean.**  The mean vibrational excitation equals the Huang–Rhys factor:
    `∑_v v P_v = S`.
    **均值。** 平均振动激发数等于 Huang–Rhys 因子：`∑_v v P_v = S`。 -/
theorem fcIntensity_tsum_mean (S : ℝ) :
    ∑' v : ℕ, (v : ℝ) * fcIntensity S v = S :=
  (hasSum_fcIntensity_mean S).tsum_eq

/-- **The second moment.**  `∑_v v² P_v = S² + S`.
    **二阶矩。** `∑_v v² P_v = S² + S`。 -/
theorem fcIntensity_tsum_secondMoment (S : ℝ) :
    ∑' v : ℕ, (v : ℝ) ^ 2 * fcIntensity S v = S ^ 2 + S :=
  (hasSum_fcIntensity_secondMoment S).tsum_eq

/-- **The variance.**  `∑_v (v - S)² P_v = S`: the variance equals the
    Huang–Rhys factor.
    **方差。** `∑_v (v - S)² P_v = S`：方差等于 Huang–Rhys 因子。 -/
theorem fcIntensity_tsum_variance (S : ℝ) :
    ∑' v : ℕ, ((v : ℝ) - S) ^ 2 * fcIntensity S v = S :=
  (hasSum_fcIntensity_variance S).tsum_eq

/-- **Poisson signature: variance equals mean.**  Combining the mean and variance
    identities gives `∑_v (v-S)² P_v = ∑_v v P_v = S`; for `S > 0` the Fano
    factor `variance / mean` is one.
    **Poisson 特征：方差等于均值。** 合并均值与方差恒等式得
    `∑_v (v-S)² P_v = ∑_v v P_v = S`；当 `S > 0` 时 Fano 因子
    `方差 / 均值` 等于一。 -/
theorem fcIntensity_variance_eq_mean (S : ℝ) :
    ∑' v : ℕ, ((v : ℝ) - S) ^ 2 * fcIntensity S v =
      ∑' v : ℕ, (v : ℝ) * fcIntensity S v := by
  rw [fcIntensity_tsum_variance, fcIntensity_tsum_mean]

/-- The sum rule is the value of the generating function at `z = 1`, so the two
    card assertions are consistent with one another.
    求和定则是生成函数在 `z = 1` 处的取值，因此卡片的两条断言彼此一致。 -/
theorem fcIntensity_sum_of_generating (S : ℝ) :
    ∑' v : ℕ, fcIntensity S v = 1 := by
  have h := fcIntensity_generating S 1
  simpa using h

/-! ### Probability interpretation -/

/-- For nonnegative `S` every Franck–Condon intensity is nonnegative.
    当 `S ≥ 0` 时每个 Franck–Condon 强度非负。 -/
theorem fcIntensity_nonneg (S : ℝ) (hS : 0 ≤ S) (v : ℕ) : 0 ≤ fcIntensity S v := by
  have h1 : 0 < Real.exp (-S) := Real.exp_pos _
  have h2 : 0 ≤ S ^ v := pow_nonneg hS v
  have h3 : 0 < (v.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos v
  unfold fcIntensity
  positivity

/-- For positive `S` every Franck–Condon intensity is strictly positive: no
    final vibrational level is dark in the Poisson envelope.
    当 `S > 0` 时每个 Franck–Condon 强度严格为正：Poisson 包络中不存在完全
    暗的末振动能级。 -/
theorem fcIntensity_pos (S : ℝ) (hS : 0 < S) (v : ℕ) : 0 < fcIntensity S v := by
  have h1 : 0 < Real.exp (-S) := Real.exp_pos _
  have h2 : 0 < S ^ v := pow_pos hS v
  have h3 : 0 < (v.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos v
  unfold fcIntensity
  positivity

/-- For nonnegative `S` every Franck–Condon intensity is at most one, as befits
    the squared overlap of two normalized vibrational states.
    当 `S ≥ 0` 时每个 Franck–Condon 强度不超过一，符合两个归一化振动态
    重叠模方应有的取值范围。 -/
theorem fcIntensity_le_one (S : ℝ) (hS : 0 ≤ S) (v : ℕ) : fcIntensity S v ≤ 1 := by
  have hsum : Summable (fcIntensity S) := (hasSum_fcIntensity S).summable
  have hnonneg : ∀ i, 0 ≤ fcIntensity S i := fun i => fcIntensity_nonneg S hS i
  have h := hsum.sum_le_tsum ({v} : Finset ℕ) (fun i _ => hnonneg i)
  rwa [Finset.sum_singleton, fcIntensity_tsum_sum] at h

/-- For nonnegative `S` the intensities of the single level `v` lie in the unit
    interval `[0, 1]`.
    当 `S ≥ 0` 时单个能级 `v` 的强度落在单位区间 `[0, 1]` 内。 -/
theorem fcIntensity_mem_unitInterval (S : ℝ) (hS : 0 ≤ S) (v : ℕ) :
    0 ≤ fcIntensity S v ∧ fcIntensity S v ≤ 1 :=
  ⟨fcIntensity_nonneg S hS v, fcIntensity_le_one S hS v⟩

/-! ### Instantiation on the displaced equal-frequency model -/

namespace DisplacedEqualFrequencyModel

variable (M : DisplacedEqualFrequencyModel)

/-- The card's sum rule for the model's intensities.
    模型强度的卡片求和定则。 -/
theorem tsum_intensity (v : ℕ) : M.intensity v = fcIntensity M.S v := rfl

/-- The card's sum rule for the model: `∑_v P_v = 1`.
    模型的卡片求和定则：`∑_v P_v = 1`。 -/
theorem tsum_sum : ∑' v : ℕ, M.intensity v = 1 :=
  fcIntensity_tsum_sum M.S

/-- The card's generating function for the model.
    模型的卡片生成函数。 -/
theorem tsum_generating (z : ℝ) :
    ∑' v : ℕ, M.intensity v * z ^ v = Real.exp (M.S * (z - 1)) :=
  fcIntensity_generating M.S z

/-- The card's mean identity for the model: `∑_v v P_v = S`.
    模型的卡片均值恒等式：`∑_v v P_v = S`。 -/
theorem tsum_mean : ∑' v : ℕ, (v : ℝ) * M.intensity v = M.S :=
  fcIntensity_tsum_mean M.S

/-- The card's variance identity for the model: `∑_v (v-S)² P_v = S`.
    模型的卡片方差恒等式：`∑_v (v-S)² P_v = S`。 -/
theorem tsum_variance :
    ∑' v : ℕ, ((v : ℝ) - M.S) ^ 2 * M.intensity v = M.S :=
  fcIntensity_tsum_variance M.S

/-- The mean vibrational excitation expressed through the geometry of the model:
    `∑_v v P_v = m ω (Δq)²/(2ħ)`.
    用模型几何表达的平均振动激发数：`∑_v v P_v = m ω (Δq)²/(2ħ)`。 -/
theorem tsum_mean_eq_geometry :
    ∑' v : ℕ, (v : ℝ) * M.intensity v = huangRhysFromGeometry M.m M.ω M.Δq M.hbar := by
  rw [tsum_mean, S_eq_geometry]

/-- The card's two displayed formulas for the Huang–Rhys factor agree:
    `λ/(ħω) = m ω (Δq)²/(2ħ)` when `λ = m ω² (Δq)²/2`.
    卡片对 Huang–Rhys 因子的两种显示在 `λ = m ω² (Δq)²/2` 时一致：
    `λ/(ħω) = m ω (Δq)²/(2ħ)`。 -/
theorem huangRhys_displays_agree :
    huangRhysFromReorganization M.reorganizationEnergy (M.hbar * M.ω) = M.S := by
  rw [huangRhysFromReorganization, ← S_eq_lambda_div]

/-- The mean vibrational excitation expressed through the reorganization
    energy: `∑_v v P_v = λ/(ħω)`, the other display of the Huang–Rhys factor in
    the card.
    用重组能表达的平均振动激发数：`∑_v v P_v = λ/(ħω)`，即卡片中 Huang–Rhys
    因子的另一种显示。 -/
theorem tsum_mean_eq_reorganization :
    ∑' v : ℕ, (v : ℝ) * M.intensity v =
      huangRhysFromReorganization M.reorganizationEnergy (M.hbar * M.ω) := by
  rw [tsum_mean, ← huangRhys_displays_agree]

/-- With no displacement (`Δq = 0`) the Huang–Rhys factor vanishes.
    无位移（`Δq = 0`）时 Huang–Rhys 因子为零。 -/
theorem S_eq_zero_of_no_displacement (h : M.Δq = 0) : M.S = 0 :=
  (S_eq_zero_iff M).mpr h

end DisplacedEqualFrequencyModel

/-! ### Non-triviality witnesses -/

/-- At zero displacement the intensities collapse to the delta distribution at
    `v = 0`: `P_0 = 1` and `P_{v+1} = 0`.  The sum rule then holds trivially, so
    the general statements must also be checked away from `S = 0`.
    零位移时强度退化为 `v = 0` 处的 δ 分布：`P_0 = 1` 且 `P_{v+1} = 0`。
    此时求和定则平凡成立，因此一般结论必须在 `S ≠ 0` 处另行检查。 -/
theorem nt_delta_at_zero : fcIntensity 0 0 = 1 ∧ ∀ v : ℕ, fcIntensity 0 (v + 1) = 0 := by
  constructor
  · unfold fcIntensity
    simp
  · intro v
    unfold fcIntensity
    simp

/-- At `S = 2` the first three intensities take the concrete values
    `P_0 = e^{-2}`, `P_1 = 2 e^{-2}`, `P_2 = 2 e^{-2}`, so the distribution is
    genuinely spread over several vibrational levels.
    在 `S = 2` 时前三个强度取具体值 `P_0 = e^{-2}`、`P_1 = 2 e^{-2}`、
    `P_2 = 2 e^{-2}`，分布确实展布在多个振动能级上。 -/
theorem nt_values_at_two :
    fcIntensity 2 0 = Real.exp (-2) ∧
      fcIntensity 2 1 = 2 * Real.exp (-2) ∧
      fcIntensity 2 2 = 2 * Real.exp (-2) := by
  have h0 : fcIntensity 2 0 = Real.exp (-2) := by unfold fcIntensity; norm_num
  have h1 : fcIntensity 2 1 = 2 * Real.exp (-2) := by unfold fcIntensity; norm_num; ring
  have h2 : fcIntensity 2 2 = 2 * Real.exp (-2) := by unfold fcIntensity; norm_num; ring
  exact ⟨h0, h1, h2⟩

/-- At `S = 1` the mean and the variance are both one, the concrete Poisson
    signature of the card.
    在 `S = 1` 时均值与方差都等于一，这正是卡片所述 Poisson 特征的具体实例。 -/
theorem nt_unit_mean_variance :
    (∑' v : ℕ, (v : ℝ) * fcIntensity 1 v = 1) ∧
      (∑' v : ℕ, ((v : ℝ) - 1) ^ 2 * fcIntensity 1 v = 1) :=
  ⟨fcIntensity_tsum_mean 1, fcIntensity_tsum_variance 1⟩

/-- The probability at `S = 2` and `v = 0` is strictly between zero and one, so
    the probability interpretation is not vacuous.
    在 `S = 2`、`v = 0` 时概率严格介于零与一之间，概率解释并非空洞。 -/
theorem nt_probability_strict : 0 < fcIntensity 2 0 ∧ fcIntensity 2 0 < 1 := by
  constructor
  · exact fcIntensity_pos 2 (by norm_num) 0
  · have h : fcIntensity 2 0 = Real.exp (-2) := nt_values_at_two.1
    rw [h]
    calc Real.exp (-2) < Real.exp 0 := by rw [Real.exp_lt_exp]; norm_num
      _ = 1 := Real.exp_zero

end

end FCPOIS

/-
  Theory TH-000087 — Franck–Condon factors and the Huang–Rhys Poisson distribution
  Root module (`entry_file`).

  The theory card describes the vibrational overlap intensities of two harmonic
  potential-energy surfaces with equal mass `m` and angular frequency `ω` whose
  equilibria are displaced by `Δq`.  Out of the initial vibrational ground state
  the Franck–Condon intensity of the final vibrational level `v` is the Poisson
  weight

      P_v = |⟨v'|0⟩|² = e^{-S} S^v / v!,      v = 0, 1, 2, …,

  with the Huang–Rhys factor `S = λ/(ħω) = m ω (Δq)²/(2ħ)`, `λ` the
  reorganization energy.  The card asserts the normalization `∑_v P_v = 1`, the
  mean `∑_v v P_v = S`, the variance `∑_v (v - S)² P_v = S` and the generating
  function `∑_v P_v z^v = e^{S(z-1)}`, and it states that these results require
  equal frequencies, harmonic surfaces, no mode mixing and a purely displaced
  equilibrium.

  Organization of the artifact.

  * `Definitions.lean` introduces the Poisson weight `FCPOIS.fcIntensity`, the two
    displayed definitions of the Huang–Rhys factor
    (`FCPOIS.huangRhysFromGeometry`, `FCPOIS.huangRhysFromReorganization`), the
    reduced Planck constant `FCPOIS.reducedPlanck` built on the shared kernel
    interface `ChemLean.Kernel.PhysicalConstants`, and the bundled displaced
    equal-frequency model `FCPOIS.DisplacedEqualFrequencyModel` together with its
    projections (positivity of `m`, `ω`, `ħ`) and the identity
    `S = λ/(ħω) = m ω (Δq)²/(2ħ)`.
  * `Proofs.lean` proves the analytic core: the exponential series, the
    normalization `∑_v P_v = 1`, the generating function, and the shift
    identities `(v+1) P_{v+1} = S P_v`, `(v+2)(v+1) P_{v+2} = S² P_v` that yield
    the mean, the falling-factorial moment, the second moment and the variance.
  * `Statements.lean` states the card's identities in `tsum` form
    (`FCPOIS.fcIntensity_tsum_sum`, `FCPOIS.fcIntensity_generating`,
    `FCPOIS.fcIntensity_tsum_mean`, `FCPOIS.fcIntensity_tsum_variance`), the
    probability interpretation `0 ≤ P_v ≤ 1`, the Poisson signature
    `FCPOIS.fcIntensity_variance_eq_mean`, the instantiation of every identity on
    the bundled model, and concrete non-triviality witnesses.
  * `Theory.lean` (this file) imports the three modules as the entry point.

  Fidelity to the card.  The formalization proves exactly the four identities and
  their immediate probability consequences for the Poisson form that the card
  *gives* for `P_v`.  It does not re-derive the harmonic-oscillator overlap
  integral `⟨v'|0⟩ = e^{-S/2} S^{v/2}/√(v!)` from the Hermite eigenfunctions, does
  not model mode mixing or Duschinsky rotation, and does not treat surfaces of
  different frequencies; the card itself says that those cases "require a
  different overlap model".  The equality of the card's two displays of `S` is
  proved under the card's own reorganization-energy relation
  `λ = m ω² (Δq)²/2`.  All results hold for arbitrary real `S`; the probability
  interpretation additionally assumes `S ≥ 0`, which the model provides from
  `m > 0`, `ω > 0`, `ħ > 0`.

  理论卡 TH-000087 —— Franck–Condon 因子与 Huang–Rhys Poisson 分布，根模块。

  卡片描述质量 `m`、角频率 `ω` 相同而平衡位置相差 `Δq` 的两个谐振势能面，
  从初始振动基态出发、末振动能级 `v` 的 Franck–Condon 强度为 Poisson 权重
  `P_v = e^{-S} S^v / v!`，其中 Huang–Rhys 因子 `S = λ/(ħω) = m ω (Δq)²/(2ħ)`，
  `λ` 为重组能；卡片断言归一化 `∑_v P_v = 1`、均值 `∑_v v P_v = S`、
  方差 `∑_v (v-S)² P_v = S` 与生成函数 `∑_v P_v z^v = e^{S(z-1)}`，
  并指出这些结论要求等频谐振面、无模式混合且只有平衡位置位移。

  工件组织：`Definitions.lean` 给出 Poisson 权重 `FCPOIS.fcIntensity`、卡片
  两个 `S` 定义、基于共享 kernel 接口 `ChemLean.Kernel.PhysicalConstants` 的
  `ħ = h/(2π)`，以及打包的等频纯位移模型与其投影、
  `S = λ/(ħω) = m ω (Δq)²/(2ħ)` 恒等式；`Proofs.lean` 证明解析核心（指数级数、
  归一化、生成函数、位移恒等式、均值/第二阶乘矩/二阶矩/方差）；
  `Statements.lean` 以 `tsum` 形式陈述卡片四个恒等式、概率解释
  `0 ≤ P_v ≤ 1`、Poisson 特征 `FCPOIS.fcIntensity_variance_eq_mean`、
  打包模型上的实例化与非平凡性见证；本文件作为入口 import 上述三个模块。

  忠实性：本工件只证明卡片明确给出的 Poisson 形式的四个恒等式及其直接概率
  推论；不从 Hermite 本征函数重新推导重叠积分
  `⟨v'|0⟩ = e^{-S/2} S^{v/2}/√(v!)`，不建模模式混合或 Duschinsky 转动，
  也不处理频率不同的势能面（卡片明确指出这些情形“需采用其他重叠模型”）。
  卡片两种 `S` 显示在卡片自身的重组能关系 `λ = m ω² (Δq)²/2` 下证明相等。
-/
