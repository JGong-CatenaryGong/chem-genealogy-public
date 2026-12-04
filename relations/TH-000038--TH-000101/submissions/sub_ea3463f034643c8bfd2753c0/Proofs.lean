/-
  ChemRelation — proofs for the formal relation between
  TH-000038 Stern–Volmer Quenching and
  TH-000101 Kramers–Kronig Causal Optical-Response Relations.

  Contents / 内容:
  * the causal single-pole response `lorentzSusceptibility` is analytic and
    bounded in the upper half-plane, decays along the real axis, is
    conjugate-symmetric, has even dispersion and odd absorption
    (`lorentz_causal`, `lorentz_conj`, `lorentz_even`, `lorentz_odd`);
  * its static dispersion satisfies `χ'_Γ(0) = 1/Γ`
    (`staticDispersion_eq_chi_re_zero`, `staticDispersion_eq_inv`);
  * under the explicit bridge `LorentzBridge`, the left endpoint's lifetime
    reading equals the ratio of the two static dispersions
    (`lifetimeRatio_eq_staticDispersionRatio`);
  * the Stern–Volmer line splits into the even sector `1` (intercept) and the
    odd sector `K_SV*q` (slope excess) (`svEvenPart_eq_one`, `svOddPart_eq`);
  * the direct frequency embedding is impossible for nontrivial quenching: an
    affine line with nonzero slope is not even, so it cannot be the dispersion
    part of a conjugate-symmetric Kramers–Kronig susceptibility
    (`affine_not_even`, `no_KKR_dispersion_of_nontrivial_SV`).

  All results are closed proofs: no `sorry`, no `admit`, no custom axiom, no
  `native_decide`, no `unsafe`.  The only assumptions beyond the explicit
  hypotheses are the standard Lean/Mathlib axioms.
-/
import Definitions

namespace ChemRelation

open SternVolmer Filter Complex

noncomputable section

/-! ## Structural properties of the single-pole response -/

/-- 偶色散（中文）：单极点响应的 `χ'_Γ(ω) = Γ/(Γ²+ω²)` 关于频率为偶函数。

Even dispersion: the single-pole dispersion `χ'_Γ(ω) = Γ/(Γ²+ω²)` is even in
the frequency. -/
theorem lorentz_even (Γ : ℝ) (hΓ : 0 < Γ) :
    KKR.EvenDispersion (lorentzSusceptibility Γ hΓ) := by
  intro ω
  show lorentzDispersion Γ (-ω) = lorentzDispersion Γ ω
  unfold lorentzDispersion
  rw [neg_sq]

/-- 奇吸收（中文）：单极点响应的 `χ''_Γ(ω) = ω/(Γ²+ω²)` 关于频率为奇函数。

Odd absorption: the single-pole absorption `χ''_Γ(ω) = ω/(Γ²+ω²)` is odd in
the frequency. -/
theorem lorentz_odd (Γ : ℝ) (hΓ : 0 < Γ) :
    KKR.OddAbsorption (lorentzSusceptibility Γ hΓ) := by
  intro ω
  show lorentzAbsorption Γ (-ω) = -lorentzAbsorption Γ ω
  unfold lorentzAbsorption
  rw [neg_sq]
  ring

/-- 共轭对称（中文）：单极点响应满足 `χ_Γ(-ω) = χ_Γ(ω)*`（右端接口的
`star` 约定），因为它来自实值时间域响应。

Conjugate symmetry: the single-pole response satisfies
`χ_Γ(-ω) = χ_Γ(ω)*` in the right endpoint's `star` convention, as expected
for a real-valued time-domain response. -/
theorem lorentz_conj (Γ : ℝ) (hΓ : 0 < Γ) :
    KKR.ConjugateSymmetry (lorentzSusceptibility Γ hΓ) := by
  intro ω
  have hneg : (-(ω : ℂ)) = ((-ω : ℝ) : ℂ) := by simp
  rw [hneg]
  rw [(lorentzSusceptibility Γ hΓ).chi_ofReal (-ω)]
  rw [(lorentzSusceptibility Γ hΓ).chi_ofReal ω]
  unfold KKR.star
  show (lorentzDispersion Γ (-ω) : ℂ)
        + Complex.I * (lorentzAbsorption Γ (-ω) : ℂ)
      = ((lorentzDispersion Γ ω : ℂ)
          + Complex.I * (lorentzAbsorption Γ ω : ℂ)).re
        - ((lorentzDispersion Γ ω : ℂ)
          + Complex.I * (lorentzAbsorption Γ ω : ℂ)).im * Complex.I
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    add_zero, zero_add]
  unfold lorentzDispersion lorentzAbsorption
  push_cast
  rw [neg_sq]
  ring_nf

/-- 上半平面有界（中文）：当 `Γ > 0` 时，`‖χ_Γ(z)‖ ≤ 1/Γ` 对所有
`Im z ≥ 0` 成立。

Upper-half-plane boundedness: for `Γ > 0`, `‖χ_Γ(z)‖ ≤ 1/Γ` for every `z`
with `Im z ≥ 0`. -/
theorem lorentz_bounded (Γ : ℝ) (hΓ : 0 < Γ) :
    KKR.BoundedUpperHalfPlane (lorentzSusceptibility Γ hΓ).chi := by
  refine ⟨1 / Γ, ?_⟩
  intro z hz
  show ‖lorentzChi Γ z‖ ≤ 1 / Γ
  unfold lorentzChi
  have hden : (Γ : ℂ) - Complex.I * z ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, zero_mul, one_mul, Complex.zero_re] at hre
    nlinarith
  have hsq : Γ ^ 2 ≤ Complex.normSq ((Γ : ℂ) - Complex.I * z) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      add_zero, zero_add, sub_zero]
    nlinarith [sq_nonneg z.re, hz, hΓ]
  have hsq' : Γ ^ 2 ≤ ‖(Γ : ℂ) - Complex.I * z‖ ^ 2 := by
    simpa [Complex.sq_norm] using hsq
  have hnorm : Γ ≤ ‖(Γ : ℂ) - Complex.I * z‖ := by
    nlinarith [norm_nonneg ((Γ : ℂ) - Complex.I * z)]
  calc ‖(1 : ℂ) / ((Γ : ℂ) - Complex.I * z)‖
      = 1 / ‖(Γ : ℂ) - Complex.I * z‖ := by rw [norm_div, norm_one]
    _ ≤ 1 / Γ := one_div_le_one_div_of_le hΓ hnorm

/-- 实轴无穷远衰减（中文）：当 `Re z → +∞` 时 `χ_Γ(z) → 0`。

Decay along the real axis: `χ_Γ(z) → 0` as `Re z → +∞`. -/
theorem lorentz_decay (Γ : ℝ) (hΓ : 0 < Γ) :
    KKR.DecaysAtInfinity (lorentzSusceptibility Γ hΓ).chi := by
  show Tendsto (lorentzChi Γ) (comap Complex.re atTop) (nhds 0)
  unfold lorentzChi
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hre : Tendsto (fun z : ℂ => z.re) (comap Complex.re atTop) atTop :=
    Filter.tendsto_comap
  have hinv : Tendsto (fun z : ℂ => (z.re)⁻¹) (comap Complex.re atTop) (nhds 0) :=
    tendsto_inv_atTop_zero.comp hre
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards with z
    exact norm_nonneg _
  · filter_upwards [hre.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
    have hden : (Γ : ℂ) - Complex.I * z ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, Complex.zero_im] at him
      nlinarith
    have hsq : z.re ^ 2 ≤ Complex.normSq ((Γ : ℂ) - Complex.I * z) := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        add_zero, zero_add, sub_zero]
      nlinarith [sq_nonneg (Γ + z.im), hΓ]
    have hsq' : z.re ^ 2 ≤ ‖(Γ : ℂ) - Complex.I * z‖ ^ 2 := by
      simpa [Complex.sq_norm] using hsq
    have hnorm : z.re ≤ ‖(Γ : ℂ) - Complex.I * z‖ := by
      nlinarith [norm_nonneg ((Γ : ℂ) - Complex.I * z)]
    calc ‖(1 : ℂ) / ((Γ : ℂ) - Complex.I * z)‖
        = 1 / ‖(Γ : ℂ) - Complex.I * z‖ := by rw [norm_div, norm_one]
      _ ≤ 1 / z.re := one_div_le_one_div_of_le hz hnorm
      _ = (z.re)⁻¹ := by rw [one_div]

set_option maxHeartbeats 1000000 in
/-- 卡片的上半平面数据（中文）：单极点响应满足右端接口的
`KKR.CausalAnalyticData`（上半平面解析、有界、沿实轴衰减）。

The Card's upper-half-plane data: the single-pole response satisfies the right
endpoint's `KKR.CausalAnalyticData` (analytic in the upper half-plane, bounded,
decaying along the real axis). -/
theorem lorentz_causal (Γ : ℝ) (hΓ : 0 < Γ) :
    KKR.CausalAnalyticData (lorentzSusceptibility Γ hΓ) where
  analytic_uhp := by
    intro z hz
    show AnalyticAt ℂ (lorentzChi Γ) z
    unfold lorentzChi
    have hden : (Γ : ℂ) - Complex.I * z ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, zero_mul, one_mul, Complex.zero_re] at hre
      nlinarith
    exact analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      hden
  bounded := lorentz_bounded Γ hΓ
  decay := lorentz_decay Γ hΓ

/-! ## Static dispersion of the single-pole response -/

/-- 静态色散与接口的对应（中文）：`staticDispersion Γ` 等于单极点响应
`lorentzSusceptibility Γ hΓ` 在零频处的色散分量 `chi_re 0`。

Identification with the interface: `staticDispersion Γ` equals `chi_re 0` of
the single-pole response `lorentzSusceptibility Γ hΓ`. -/
theorem staticDispersion_eq_chi_re_zero (Γ : ℝ) (hΓ : 0 < Γ) :
    staticDispersion Γ = (lorentzSusceptibility Γ hΓ).chi_re 0 :=
  rfl

/-- 静态色散闭式（中文）：`χ'_Γ(0) = 1/Γ`（`Γ > 0`）。

Closed form of the static dispersion: `χ'_Γ(0) = 1/Γ` for `Γ > 0`. -/
theorem staticDispersion_eq_inv (Γ : ℝ) (hΓ : 0 < Γ) :
    staticDispersion Γ = 1 / Γ := by
  unfold staticDispersion lorentzDispersion
  field_simp [ne_of_gt hΓ]
  ring

/-- 寿命比与静态色散比（中文）：当 `k0 > 0` 且总衰变率 `Γ(q) = k0+kq*q > 0`
时，左端的寿命读数 `τ0/τ(q)` 等于两个单极点响应（线宽分别为 `k0` 与
`Γ(q)`）的静态色散之比 `χ'_{k0}(0)/χ'_{Γ(q)}(0)`。

Lifetime ratio versus static-dispersion ratio: for `k0 > 0` and positive total
decay rate `Γ(q) = k0+kq*q`, the left endpoint's lifetime reading `τ0/τ(q)`
equals the ratio of the static dispersions
`χ'_{k0}(0)/χ'_{Γ(q)}(0)` of the two single-pole responses with linewidths
`k0` and `Γ(q)`. -/
theorem lifetimeRatio_eq_staticDispersionRatio (k0 kq q : ℝ) (hk0 : 0 < k0)
    (hΓ : 0 < SternVolmer.totalDecayRate k0 kq q) :
    SternVolmer.lifetimeRatio k0 kq q
      = staticDispersion k0
        / staticDispersion (SternVolmer.totalDecayRate k0 kq q) := by
  unfold staticDispersion lorentzDispersion
  unfold SternVolmer.lifetimeRatio SternVolmer.intrinsicLifetime
    SternVolmer.quenchedLifetime
  field_simp [ne_of_gt hk0, ne_of_gt hΓ]
  ring

/-! ## Even/odd sectors of the Stern–Volmer line -/

/-- 偶扇区（中文）：当 `k0 ≠ 0` 时，Stern–Volmer 直线的偶部分恒为 1
（截距）。

Even sector: for `k0 ≠ 0` the even part of the Stern–Volmer line is the
constant `1` (the intercept). -/
theorem svEvenPart_eq_one (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    svEvenPart k0 kq q = 1 := by
  unfold svEvenPart
  rw [SternVolmer.sternVolmer_ratio_eq k0 kq q hk0,
    SternVolmer.sternVolmer_ratio_eq k0 kq (-q) hk0]
  ring

/-- 奇扇区（中文）：当 `k0 ≠ 0` 时，Stern–Volmer 直线的奇部分为
`K_SV*q`（斜率超出项）。

Odd sector: for `k0 ≠ 0` the odd part of the Stern–Volmer line is
`K_SV*q` (the slope excess). -/
theorem svOddPart_eq (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    svOddPart k0 kq q = SternVolmer.sternVolmerConstant k0 kq * q := by
  unfold svOddPart
  rw [SternVolmer.sternVolmer_ratio_eq k0 kq q hk0,
    SternVolmer.sternVolmer_ratio_eq k0 kq (-q) hk0]
  ring

/-! ## The direct frequency embedding is impossible -/

/-- 非平凡仿射函数不是偶函数（中文）：若 `b ≠ 0`，则 `ω ↦ a + b*ω`
不满足 `f(-ω) = f(ω)`。

A nontrivial affine function is not even: if `b ≠ 0`, then `ω ↦ a + b*ω`
does not satisfy `f(-ω) = f(ω)`. -/
theorem affine_not_even (a b : ℝ) (hb : b ≠ 0) :
    ¬ (∀ ω : ℝ, a + b * (-ω) = a + b * ω) := by
  intro h
  have h1 := h 1
  have hb0 : b = 0 := by linarith
  exact hb hb0

/-- 直接频率嵌入不可能（中文）：若把猝灭剂浓度 `q` 识别为角频率 `ω`、
把 Stern–Volmer 比值识别为色散分量 `χ'`，则不存在满足右端接口
`KKR.EvenDispersion` 的 susceptibility 能逐点重现该直线——除非
`K_SV = 0`，即猝灭效应为零。这排除了「SV 直线就是 KK 色散曲线」这一
朴素候选映射。

The direct frequency embedding is impossible: if the quencher concentration
`q` is identified with the angular frequency `ω` and the Stern–Volmer ratio
with the dispersion part `χ'`, then no `KKR.Susceptibility` satisfying the
right endpoint's `KKR.EvenDispersion` reproduces the line pointwise — unless
`K_SV = 0`, i.e. unless there is no quenching.  This rules out the naive
candidate mapping "the Stern–Volmer line is a Kramers–Kronig dispersion
curve". -/
theorem no_KKR_dispersion_of_nontrivial_SV (k0 kq : ℝ) (hk0 : k0 ≠ 0)
    (hkq : kq ≠ 0) :
    ¬ ∃ χ : KKR.Susceptibility,
        KKR.EvenDispersion χ ∧
          (∀ ω : ℝ, χ.chi_re ω = SternVolmer.sternVolmerRatio k0 kq ω) := by
  rintro ⟨χ, heven, hχ⟩
  have hK : SternVolmer.sternVolmerConstant k0 kq ≠ 0 := div_ne_zero hkq hk0
  apply affine_not_even 1 (SternVolmer.sternVolmerConstant k0 kq) hK
  intro ω
  have h := heven ω
  rw [hχ (-ω), hχ ω,
    SternVolmer.sternVolmer_ratio_eq k0 kq (-ω) hk0,
    SternVolmer.sternVolmer_ratio_eq k0 kq ω hk0] at h
  exact h

end

end ChemRelation
