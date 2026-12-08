/-
  Theory TH-000166 — BEER — Beer–Lambert Absorption Law and Absorbance Additivity
  （Beer–Lambert吸收定律与吸光度加和性）
  Proofs/Attenuation.lean — 微分衰减定律的求解 / solving the differential attenuation law

  【中文】卡片的第一步是对 $dP/P=-\alpha C\,dx$ “沿光程积分”。本模块用积分因子把这一步做成
  定理：若光功率 $P$ 在 $[0,b]$ 上满足 $P'=-kP$（$k=\alpha C$），则乘以 $e^{kx}$ 后的
  $P(x)e^{kx}$ 导数处处为零，由 Lagrange 中值定理它是常数，于是
  $$P(x)=P(0)\,e^{-kx},\qquad 0\le x\le b.$$
  由此得到：$P(0)>0$ 时整条光程上 $P>0$（正性是推论而不是假设），任意两点的对数之比与指数之比
  $$\ln\frac{P(x)}{P(y)}=k\,(y-x),\qquad \frac{P(x)}{P(y)}=e^{-k(y-x)}.$$
  另外证明参考光束 `expBeam` 确实满足定律（假设非空）。

  [English] The first step of the card is to "integrate over path" the law $dP/P=-\alpha C\,dx$.
  This module makes that step a theorem via an integrating factor: if the power $P$ satisfies
  $P'=-kP$ on $[0,b]$ (with $k=\alpha C$), then $P(x)e^{kx}$ has zero derivative everywhere, so it
  is constant by Lagrange's mean value theorem, whence
  $$P(x)=P(0)\,e^{-kx},\qquad 0\le x\le b.$$
  Consequently, when $P(0)>0$ the power is positive along the whole path (positivity is a
  conclusion, not a hypothesis), and for any two points
  $$\ln\frac{P(x)}{P(y)}=k\,(y-x),\qquad \frac{P(x)}{P(y)}=e^{-k(y-x)}.$$
  It is also proved that the reference beam `expBeam` does satisfy the law (the hypotheses are
  nonempty).
-/
import Definitions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Set

namespace Beer

section Attenuation

/-- 【中文】指数因子的导数：$\dfrac{d}{dy}e^{ky}=k\,e^{ky}$。

[English] Derivative of the exponential factor: $\dfrac{d}{dy}e^{ky}=k\,e^{ky}$. -/
theorem hasDerivAt_expFactor (k : ℝ) (x : ℝ) :
    HasDerivAt (fun y => Real.exp (k * y)) (Real.exp (k * x) * k) x := by
  apply HasDerivAt.exp
  simpa using (hasDerivAt_id x).const_mul k

/-- 【中文】积分因子：满足定律时 $y\mapsto P(y)\,e^{ky}$ 在光程上每一点的导数都是零。

[English] Integrating factor: under the law, $y\mapsto P(y)\,e^{ky}$ has derivative zero at every
point of the path. -/
theorem hasDerivAt_integratingFactor {P : ℝ → ℝ} {k b : ℝ} (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b,
      HasDerivAt (fun y => P y * Real.exp (k * y)) 0 x := by
  intro x hx
  exact ((hlaw x hx).mul (hasDerivAt_expFactor k x)).congr_deriv (by ring)

/-- 【中文】积分因子是常数：$P(x)\,e^{kx}=P(0)$（$0\le x\le b$）。对 $x>0$ 在 $[0,x]$ 上用
Lagrange 中值定理。

[English] The integrating factor is constant: $P(x)\,e^{kx}=P(0)$ for $0\le x\le b$. For $x>0$ this
is Lagrange's mean value theorem on $[0,x]$. -/
theorem integratingFactor_const {P : ℝ → ℝ} {k b : ℝ} (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b, P x * Real.exp (k * x) = P 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    simp
  · have hQ' := hasDerivAt_integratingFactor hlaw
    have hcont : ContinuousOn (fun y => P y * Real.exp (k * y)) (Set.Icc 0 x) :=
      (HasDerivAt.continuousOn hQ').mono (Set.Icc_subset_Icc (le_refl 0) hx.2)
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun y => P y * Real.exp (k * y))
      (fun _ => (0 : ℝ)) h0 hcont
      (fun y hy => hQ' y (Set.Icc_subset_Icc (le_refl 0) hx.2 (Set.Ioo_subset_Icc_self hy)))
    have hzero : P 0 * Real.exp (k * 0) = P 0 := by simp
    rw [hzero] at hceq
    have h2 : (0 : ℝ) * (x - 0) = P x * Real.exp (k * x) - P 0 :=
      (eq_div_iff (sub_ne_zero.mpr h0.ne')).mp hceq
    rw [← sub_eq_zero, ← h2]
    ring

/-- 【中文】衰减定律的解（指数形式）：$P(x)=P(0)\,e^{-kx}$，$0\le x\le b$。这就是卡片所说的
“对浓度和光程的指数依赖”。不需要正性、不需要 $b>0$。

[English] Solution of the attenuation law (exponential form): $P(x)=P(0)\,e^{-kx}$ for
$0\le x\le b$. This is the "exponential dependence on concentration and optical path length" of the
card. Neither positivity nor $b>0$ is needed. -/
theorem solution {P : ℝ → ℝ} {k b : ℝ} (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b, P x = P 0 * Real.exp (-(k) * x) := by
  intro x hx
  have h := integratingFactor_const hlaw x hx
  have h0 : Real.exp (-(k) * x) * Real.exp (k * x) = 1 := by
    rw [← Real.exp_add, show -(k) * x + k * x = 0 by ring, Real.exp_zero]
  apply (mul_right_cancel₀ (Real.exp_ne_zero (k * x)))
  rw [h, mul_assoc, h0, mul_one]

/-- 【中文】正性是推论：只要入射功率 $P(0)>0$，整条光程上 $P(x)>0$。

[English] Positivity is a conclusion: as soon as the incident power $P(0)$ is positive, $P(x)>0$
along the whole path. -/
theorem pos_of_law {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b, 0 < P x := by
  intro x hx
  rw [solution hlaw x hx]
  positivity

/-- 【中文】参考光束满足定律：`expBeam P₀ k` 在任意区间上满足衰减系数为 $k$ 的微分衰减定律
（主定理的假设非空）。

[English] The reference beam satisfies the law: `expBeam P₀ k` satisfies the differential
attenuation law with coefficient $k$ on every interval (the hypotheses of the main theorems are
nonempty). -/
theorem expBeam_satisfies_law (P₀ k : ℝ) (b : ℝ) : attenuationLaw (expBeam P₀ k) k b := by
  intro x _
  have h : HasDerivAt (fun y => P₀ * Real.exp (-(k) * y))
      (P₀ * (Real.exp (-(k) * x) * -(k))) x :=
    (hasDerivAt_expFactor (-(k)) x).const_mul P₀
  exact h.congr_deriv (by simp only [expBeam]; ring)

/-- 【中文】参考光束的入射功率 $P_0$。

[English] The incident power of the reference beam is $P_0$. -/
theorem expBeam_zero (P₀ k : ℝ) : expBeam P₀ k 0 = P₀ := by
  simp [expBeam]

/-- 【中文】正入射功率的参考光束处处为正。

[English] The reference beam with positive incident power is positive everywhere. -/
theorem expBeam_pos {P₀ : ℝ} (hP0 : 0 < P₀) (k : ℝ) : ∀ x, 0 < expBeam P₀ k x := by
  intro x
  rw [expBeam]
  positivity

/-- 【中文】定律的解（透射比形式）：$P(x)/P(0)=e^{-kx}$。

[English] Solution of the law (transmittance form): $P(x)/P(0)=e^{-kx}$. -/
theorem transmittance_of_law {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b)
    {x : ℝ} (hx : x ∈ Set.Icc 0 b) : P x / P 0 = Real.exp (-(k) * x) := by
  rw [solution hlaw x hx, mul_div_cancel_left₀ _ (ne_of_gt hP0)]

/-- 【中文】定律的解（对数形式）：$\ln\dfrac{P(0)}{P(x)}=k\,x$。取 $x=b$ 就是卡片的
$\ln(P_0/P_T)=\alpha bC$（$k=\alpha C$）。

[English] Solution of the law (logarithmic form): $\ln\dfrac{P(0)}{P(x)}=k\,x$. With $x=b$ this is
the card's $\ln(P_0/P_T)=\alpha bC$ (where $k=\alpha C$). -/
theorem log_ratio {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b)
    {x : ℝ} (hx : x ∈ Set.Icc 0 b) : Real.log (P 0 / P x) = k * x := by
  rw [← inv_div, Real.log_inv, transmittance_of_law hP0 hlaw hx, Real.log_exp]
  ring

/-- 【中文】任意两点之间的指数之比：$P(x)/P(y)=e^{k(y-x)}$。

[English] Exponential ratio between any two points of the path: $P(x)/P(y)=e^{k(y-x)}$. -/
theorem exp_ratio_two_points {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 b) (hy : y ∈ Set.Icc 0 b) :
    P x / P y = Real.exp (k * (y - x)) := by
  have key : Real.exp (k * (y - x)) * (P 0 * Real.exp (-(k) * y))
      = P 0 * Real.exp (-(k) * x) := by
    rw [mul_left_comm, ← Real.exp_add,
      show k * (y - x) + -(k) * y = -(k) * x by ring]
  rw [solution hlaw x hx, solution hlaw y hy,
    div_eq_iff (by positivity : P 0 * Real.exp (-(k) * y) ≠ 0)]
  exact key.symm

/-- 【中文】任意两点之间的对数之比：$\ln\dfrac{P(x)}{P(y)}=k\,(y-x)$（光程可加性的基础）。

[English] Logarithmic ratio between any two points of the path: $\ln\dfrac{P(x)}{P(y)}=k\,(y-x)$
(the basis of path additivity). -/
theorem log_ratio_two_points {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0) (hlaw : attenuationLaw P k b)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 b) (hy : y ∈ Set.Icc 0 b) :
    Real.log (P x / P y) = k * (y - x) := by
  rw [exp_ratio_two_points hP0 hlaw hx hy, Real.log_exp]

/-- 【中文】光程上每一点处相对衰减率等于 $-k$：$P'(x)/P(x)=-k$（$P(0)>0$ 时）。

[English] The relative attenuation rate equals $-k$ at every point of the path:
$P'(x)/P(x)=-k$ (when $P(0)>0$). -/
theorem deriv_div_self_of_law {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b, deriv P x / P x = -(k) := by
  intro x hx
  rw [(hlaw x hx).deriv]
  exact mul_div_cancel_right₀ _ (ne_of_gt (pos_of_law hP0 hlaw x hx))

/-- 【中文】对数光束的导数：$(\ln P)'=-k$ 在 $[0,b]$ 上处处成立（$P(0)>0$ 时）。这是“沿光程
积分”时被积函数的来源。

[English] Derivative of the logarithmic beam: $(\ln P)'=-k$ holds on all of $[0,b]$ (when
$P(0)>0$). This is the integrand of the "integration over the path". -/
theorem hasDerivAt_log_of_law {P : ℝ → ℝ} {k b : ℝ} (hP0 : 0 < P 0)
    (hlaw : attenuationLaw P k b) :
    ∀ x ∈ Set.Icc 0 b, HasDerivAt (fun x => Real.log (P x)) (-(k)) x := by
  intro x hx
  have hpx := pos_of_law hP0 hlaw x hx
  exact ((hlaw x hx).log (ne_of_gt hpx)).congr_deriv
    (mul_div_cancel_right₀ _ (ne_of_gt hpx))

end Attenuation

end Beer
