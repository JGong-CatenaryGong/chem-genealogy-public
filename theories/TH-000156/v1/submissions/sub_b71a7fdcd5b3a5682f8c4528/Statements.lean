/-
TH-000156 (CCR) — 正则对易关系与 Heisenberg 不确定性：陈述层。

本文件逐条对应理论卡：交换子代数（第 1 节）、态的矩与协方差（第 2 节）、由
Cauchy–Schwarz 给出的 Robertson 界（第 3 节）、CCR 给出 $\\sigma_x\\sigma_p\\ge\\hbar/2$
（第 4 节）、共轭变量不能同时定域（第 5 节）、位置表象中 $[\\hat x,\\hat p]=i\\hbar$
（第 6 节）、不同方向的坐标与动量对易（第 7 节）。

This file follows the theory card clause by clause: the commutator algebra (§1), moments
and covariance of a state (§2), the Robertson bound obtained from Cauchy–Schwarz (§3),
$\\sigma_x\\sigma_p\\ge\\hbar/2$ from the CCR (§4), the impossibility of simultaneous sharp
localization of conjugate variables (§5), $[\\hat x,\\hat p]=i\\hbar$ in the position
representation (§6), and the commutation of coordinates and momenta in different directions (§7).
-/
import Definitions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

open scoped ComplexInnerProductSpace ComplexConjugate
open ChemLean.Kernel (Dimension Quantity PhysicalConstants)

namespace CCR

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## 1. 交换子代数 / the commutator algebra -/

theorem commutator_self (A : H →L[ℂ] H) : commutator A A = 0 := by
  simp [commutator]

theorem commutator_antisymm (A B : H →L[ℂ] H) : commutator A B = -commutator B A := by
  simp [commutator]

theorem commutator_add_left (A B C : H →L[ℂ] H) :
    commutator (A + B) C = commutator A C + commutator B C := by
  simp only [commutator, add_mul, mul_add]
  abel

theorem commutator_add_right (A B C : H →L[ℂ] H) :
    commutator A (B + C) = commutator A B + commutator A C := by
  simp only [commutator, add_mul, mul_add]
  abel

theorem commutator_smul_left (c : ℂ) (A B : H →L[ℂ] H) :
    commutator (c • A) B = c • commutator A B := by
  simp only [commutator, smul_sub, smul_mul_assoc, mul_smul_comm]

theorem commutator_smul_right (c : ℂ) (A B : H →L[ℂ] H) :
    commutator A (c • B) = c • commutator A B := by
  simp only [commutator, smul_sub, mul_smul_comm, smul_mul_assoc]

/-- 交换子满足 Jacobi 恒等式 $[[A,B],C]+[[B,C],A]+[[C,A],B]=0$。
    The commutator satisfies the Jacobi identity $[[A,B],C]+[[B,C],A]+[[C,A],B]=0$. -/
theorem commutator_jacobi (A B C : H →L[ℂ] H) :
    commutator (commutator A B) C + commutator (commutator B C) A +
      commutator (commutator C A) B = 0 := by
  simp only [commutator]
  noncomm_ring

/-! ## 2. 态的矩与协方差 / moments and covariance of a state -/

/-- 自伴算符的期望是实数：$\\langle A\\psi,\\psi\\rangle=\\langle A\\rangle$。
    The expectation of a self-adjoint operator is real: $\\langle A\\psi,\\psi\\rangle=\\langle A\\rangle$. -/
theorem mean_inner {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H) :
    ⟪A ψ, ψ⟫ = (((mean A ψ : ℝ)) : ℂ) := by
  have h2 : (starRingEnd ℂ) ⟪A ψ, ψ⟫ = ⟪ψ, A ψ⟫ := by
    simpa using inner_conj_symm (𝕜 := ℂ) ψ (A ψ)
  have h1 : (starRingEnd ℂ) ⟪A ψ, ψ⟫ = ⟪A ψ, ψ⟫ := by
    rw [h2]
    simpa using (hA.isSymmetric ψ ψ).symm
  exact (Complex.conj_eq_iff_re.mp h1).symm

theorem inner_apply_mean {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (ψ : H) :
    ⟪ψ, A ψ⟫ = (((mean A ψ : ℝ)) : ℂ) := by
  have h2 : (starRingEnd ℂ) ⟪A ψ, ψ⟫ = ⟪ψ, A ψ⟫ := by
    simpa using inner_conj_symm (𝕜 := ℂ) ψ (A ψ)
  rw [← h2, mean_inner hA ψ, Complex.conj_ofReal]

/-- 中心化向量与态正交：$\\langle (A-\\langle A\\rangle)\\psi,\\psi\\rangle=0$（归一化态）。
    The centred vector is orthogonal to the state, $\\langle (A-\\langle A\\rangle)\\psi,\\psi\\rangle=0$,
    for a normalized state. -/
theorem inner_centered_self {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hψ : ‖ψ‖ = 1) :
    ⟪centered A ψ, ψ⟫ = 0 := by
  rw [centered, inner_sub_left, inner_smul_left, mean_inner hA ψ, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K, hψ]
  norm_num

theorem inner_self_centered {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hψ : ‖ψ‖ = 1) :
    ⟪ψ, centered A ψ⟫ = 0 := by
  rw [centered, inner_sub_right, inner_smul_right, inner_apply_mean hA ψ,
    inner_self_eq_norm_sq_to_K, hψ]
  norm_num

/-- 协方差核：$\\langle(A-\\langle A\\rangle)\\psi,(B-\\langle B\\rangle)\\psi\\rangle
    =\\langle A\\psi,B\\psi\\rangle-\\langle A\\rangle\\langle B\\rangle$。
    The covariance kernel: $\\langle(A-\\langle A\\rangle)\\psi,(B-\\langle B\\rangle)\\psi\\rangle
    =\\langle A\\psi,B\\psi\\rangle-\\langle A\\rangle\\langle B\\rangle$. -/
theorem inner_centered_centered {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hψ : ‖ψ‖ = 1) :
    ⟪centered A ψ, centered B ψ⟫ =
      ⟪A ψ, B ψ⟫ - (((mean A ψ * mean B ψ : ℝ)) : ℂ) := by
  have hX := inner_centered_self hA hψ
  have hY := inner_apply_mean hB ψ
  calc ⟪centered A ψ, centered B ψ⟫
      = ⟪centered A ψ, B ψ⟫ - ⟪centered A ψ, (((mean B ψ : ℝ)) : ℂ) • ψ⟫ := by
        rw [show centered B ψ = B ψ - (((mean B ψ : ℝ)) : ℂ) • ψ from rfl, inner_sub_right]
    _ = ⟪centered A ψ, B ψ⟫ - (((mean B ψ : ℝ)) : ℂ) * ⟪centered A ψ, ψ⟫ := by
        rw [inner_smul_right]
    _ = ⟪centered A ψ, B ψ⟫ := by rw [hX, mul_zero, sub_zero]
    _ = ⟪A ψ, B ψ⟫ - (((mean A ψ : ℝ)) : ℂ) * ⟪ψ, B ψ⟫ := by
        rw [show centered A ψ = A ψ - (((mean A ψ : ℝ)) : ℂ) • ψ from rfl, inner_sub_left,
          inner_smul_left, Complex.conj_ofReal]
    _ = ⟪A ψ, B ψ⟫ - (((mean A ψ * mean B ψ : ℝ)) : ℂ) := by
        rw [hY, ← Complex.ofReal_mul]

theorem variance_nonneg (A : H →L[ℂ] H) (ψ : H) : 0 ≤ variance A ψ :=
  sq_nonneg _

/-- 标准差就是中心化向量的范数：$\\sigma_A=\\|(A-\\langle A\\rangle)\\psi\\|$。
    The standard deviation is the norm of the centred vector, $\\sigma_A=\\|(A-\\langle A\\rangle)\\psi\\|$. -/
theorem stdDev_eq_norm (A : H →L[ℂ] H) (ψ : H) : stdDev A ψ = ‖centered A ψ‖ := by
  rw [stdDev, variance, Real.sqrt_sq (norm_nonneg _)]

theorem variance_eq_stdDev_sq (A : H →L[ℂ] H) (ψ : H) :
    variance A ψ = stdDev A ψ ^ 2 := by
  rw [stdDev_eq_norm, variance]

/-! ## 3. Robertson 界（Cauchy–Schwarz）/ the Robertson bound -/

/-- 交换子的期望：$\\langle[A,B]\\rangle=\\langle B\\psi,A\\psi\\rangle-\\langle A\\psi,B\\psi\\rangle$。
    The expectation of the commutator,
    $\\langle[A,B]\\rangle=\\langle B\\psi,A\\psi\\rangle-\\langle A\\psi,B\\psi\\rangle$. -/
theorem commutator_expectation {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (ψ : H) :
    ⟪commutator A B ψ, ψ⟫ = ⟪B ψ, A ψ⟫ - ⟪A ψ, B ψ⟫ := by
  have hA' : ⟪A (B ψ), ψ⟫ = ⟪B ψ, A ψ⟫ := by simpa using hA.isSymmetric (B ψ) ψ
  have hB' : ⟪B (A ψ), ψ⟫ = ⟪A ψ, B ψ⟫ := by simpa using hB.isSymmetric (A ψ) ψ
  rw [commutator_apply, inner_sub_left, hA', hB']

theorem inner_B_A_eq_conj {A B : H →L[ℂ] H} (ψ : H) :
    ⟪B ψ, A ψ⟫ = (starRingEnd ℂ) ⟪A ψ, B ψ⟫ := by
  have h : (starRingEnd ℂ) ⟪B ψ, A ψ⟫ = ⟪A ψ, B ψ⟫ := by
    simpa using inner_conj_symm (𝕜 := ℂ) (B ψ) (A ψ)
  rw [← h]
  simp

/-- 中心化协方差的虚部只由交换子决定：把 $\\langle A\\rangle\\langle B\\rangle$ 这一实的平移消掉。
    The skew part of the centred covariance is determined by the commutator alone: the real
    shift $\\langle A\\rangle\\langle B\\rangle$ cancels. -/
theorem centered_skew_eq {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hψ : ‖ψ‖ = 1) :
    ⟪centered A ψ, centered B ψ⟫ - (starRingEnd ℂ) ⟪centered A ψ, centered B ψ⟫ =
      ⟪A ψ, B ψ⟫ - (starRingEnd ℂ) ⟪A ψ, B ψ⟫ := by
  rw [inner_centered_centered hA hB hψ, map_sub, Complex.conj_ofReal]
  ring

/-- **Robertson 不等式**：$|\\langle[A,B]\\rangle|\\le 2\\sigma_A\\sigma_B$。
    证明只用 Cauchy–Schwarz 与自伴性，不需要谱理论。
    **Robertson's inequality**: $|\\langle[A,B]\\rangle|\\le 2\\sigma_A\\sigma_B$.  The proof uses
    only Cauchy–Schwarz and self-adjointness; no spectral theory is required. -/
theorem robertson {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hψ : ‖ψ‖ = 1) :
    ‖⟪commutator A B ψ, ψ⟫‖ ≤ 2 * stdDev A ψ * stdDev B ψ := by
  have hcomm := commutator_expectation hA hB ψ
  have hBA := inner_B_A_eq_conj (A := A) (B := B) ψ
  have hskew := centered_skew_eq hA hB hψ
  have hrepr : ⟪commutator A B ψ, ψ⟫ =
      -(⟪centered A ψ, centered B ψ⟫ -
        (starRingEnd ℂ) ⟪centered A ψ, centered B ψ⟫) := by
    rw [hcomm, hBA, hskew]
    ring
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (centered A ψ) (centered B ψ)
  calc ‖⟪commutator A B ψ, ψ⟫‖
      = ‖⟪centered A ψ, centered B ψ⟫ -
          (starRingEnd ℂ) ⟪centered A ψ, centered B ψ⟫‖ := by rw [hrepr, norm_neg]
    _ ≤ ‖⟪centered A ψ, centered B ψ⟫‖ +
          ‖(starRingEnd ℂ) ⟪centered A ψ, centered B ψ⟫‖ := norm_sub_le _ _
    _ = 2 * ‖⟪centered A ψ, centered B ψ⟫‖ := by
        have h : ‖(starRingEnd ℂ) ⟪centered A ψ, centered B ψ⟫‖ =
            ‖⟪centered A ψ, centered B ψ⟫‖ := by
          simpa using (norm_inner_symm (centered A ψ) (centered B ψ)).symm
        rw [h]
        ring
    _ ≤ 2 * (‖centered A ψ‖ * ‖centered B ψ‖) := by linarith
    _ = 2 * stdDev A ψ * stdDev B ψ := by rw [stdDev_eq_norm, stdDev_eq_norm]; ring

/-! ## 4. CCR 给出 $\\sigma_x\\sigma_p\\ge\\hbar/2$ / Heisenberg from the CCR -/

theorem stdDev_nonneg (A : H →L[ℂ] H) (ψ : H) : 0 ≤ stdDev A ψ :=
  Real.sqrt_nonneg _

theorem commutator_expectation_norm {A B : H →L[ℂ] H} (ψ : H) {hbar : ℝ}
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) (hhbar : 0 ≤ hbar) :
    ‖⟪commutator A B ψ, ψ⟫‖ = hbar := by
  rw [hCCR, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hhbar]

/-- **Heisenberg 不确定性不等式**：若态 $\\psi$ 满足 $\\langle[\\hat A,\\hat B]\\rangle=i\\hbar$
    （即 CCR 在态上成立），则 $\\sigma_A\\sigma_B\\ge\\hbar/2$。
    **Heisenberg's uncertainty inequality**: if the state $\\psi$ satisfies
    $\\langle[\\hat A,\\hat B]\\rangle=i\\hbar$ (the CCR on the state), then
    $\\sigma_A\\sigma_B\\ge\\hbar/2$. -/
theorem heisenberg_of_ccr {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hhbar : 0 ≤ hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    hbar / 2 ≤ stdDev A ψ * stdDev B ψ := by
  have hrob := robertson hA hB hψ
  have hnorm := commutator_expectation_norm ψ hCCR hhbar
  linarith

/-- 平方形式：$\\sigma_A^2\\sigma_B^2\\ge(\\hbar/2)^2$（卡片中的 $\\sigma_A\\sigma_B$ 即"二阶矩"形式）。
    The squared form: $\\sigma_A^2\\sigma_B^2\\ge(\\hbar/2)^2$. -/
theorem variance_product_ge {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hhbar : 0 ≤ hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    (hbar / 2) ^ 2 ≤ variance A ψ * variance B ψ := by
  have h := heisenberg_of_ccr hA hB hψ hhbar hCCR
  have hA0 := stdDev_nonneg A ψ
  have hB0 := stdDev_nonneg B ψ
  have e1 : variance A ψ = stdDev A ψ ^ 2 := variance_eq_stdDev_sq A ψ
  have e2 : variance B ψ = stdDev B ψ ^ 2 := variance_eq_stdDev_sq B ψ
  rw [e1, e2]
  nlinarith [mul_nonneg hA0 hB0]

/-! ## 5. 共轭变量不能同时任意精确地定域 / no simultaneous sharp localization -/

/-- 本征态上方差为零：$A\\psi=\\lambda\\psi$ 且 $\\|\\psi\\|=1$ 时 $\\sigma_A^2=0$。
    The variance vanishes on an eigenvector: if $A\\psi=\\lambda\\psi$ with $\\|\\psi\\|=1$ then
    $\\sigma_A^2=0$. -/
theorem variance_eq_zero_of_eigen (A : H →L[ℂ] H) (hψ : ‖ψ‖ = 1)
    {lam : ℝ} (h : A ψ = ((lam : ℝ) : ℂ) • ψ) : variance A ψ = 0 := by
  have hmean : mean A ψ = lam := by
    simp only [mean, h, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hψ]
    norm_num
  simp only [variance, centered, hmean, h, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]

/-- 共同本征态上交换子的期望为零。
    On a common eigenvector the expectation of the commutator vanishes. -/
theorem commutator_expectation_zero_of_eigen {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hψ : ‖ψ‖ = 1) {lam mu : ℝ}
    (hAe : A ψ = ((lam : ℝ) : ℂ) • ψ) (hBe : B ψ = ((mu : ℝ) : ℂ) • ψ) :
    ⟪commutator A B ψ, ψ⟫ = 0 := by
  have hA' : ⟪A (B ψ), ψ⟫ = ⟪B ψ, A ψ⟫ := by simpa using hA.isSymmetric (B ψ) ψ
  have hB' : ⟪B (A ψ), ψ⟫ = ⟪A ψ, B ψ⟫ := by simpa using hB.isSymmetric (A ψ) ψ
  rw [commutator_apply, inner_sub_left, hA', hB', hAe, hBe]
  rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  rw [Complex.conj_ofReal, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, hψ]
  norm_num
  ring

/-- **CCR 禁止同时精确确定**：若 $i\\hbar$ 出现在 $\\langle[\\hat A,\\hat B]\\rangle$ 中且
    $\\hbar>0$，则 $\\sigma_A^2$ 与 $\\sigma_B^2$ 不可能同时为零。
    **The CCR forbids simultaneous sharpness**: if $i\\hbar$ appears in
    $\\langle[\\hat A,\\hat B]\\rangle$ with $\\hbar>0$, then $\\sigma_A^2$ and $\\sigma_B^2$ cannot both
    vanish. -/
theorem no_simultaneous_sharpness {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hpos : 0 < hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    ¬ (variance A ψ = 0 ∧ variance B ψ = 0) := by
  rintro ⟨hVA, hVB⟩
  have h := heisenberg_of_ccr hA hB hψ hpos.le hCCR
  have hA0 : stdDev A ψ = 0 := by
    rw [stdDev_eq_norm]
    have : variance A ψ = ‖centered A ψ‖ ^ 2 := rfl
    rw [hVA] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this.symm
  have hB0 : stdDev B ψ = 0 := by
    rw [stdDev_eq_norm]
    have : variance B ψ = ‖centered B ψ‖ ^ 2 := rfl
    rw [hVB] at this
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this.symm
  rw [hA0, hB0, mul_zero] at h
  linarith

/-- **CCR 排除共同本征态**：$\\hbar>0$ 时位置与动量的共轭对没有共同本征矢量（不能共享完备的
    确定本征态集）。
    **The CCR excludes common eigenvectors**: for $\\hbar>0$ a conjugate pair has no common
    eigenvector, i.e. position and momentum cannot share a complete set of sharp eigenstates. -/
theorem ccr_excludes_common_eigenvector {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hpos : 0 < hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    ¬ ∃ lam mu : ℝ, A ψ = ((lam : ℝ) : ℂ) • ψ ∧ B ψ = ((mu : ℝ) : ℂ) • ψ := by
  rintro ⟨lam, mu, hAe, hBe⟩
  have hzero := commutator_expectation_zero_of_eigen hA hB hψ hAe hBe
  have hnorm := commutator_expectation_norm ψ hCCR hpos.le
  rw [hzero, norm_zero] at hnorm
  linarith

/-! ## 6. 位置表象中的 $[\\hat x,\\hat p]=i\\hbar$ / the CCR in the position representation -/

/-- **位置表象中的正则对易关系**：对可微的 $f$，逐点有
    $[\\hat x,\\hat p]f(x)=\\big(\\hat x(\\hat pf)-\\hat p(\\hat xf)\\big)(x)=i\\hbar\\,f(x)$，
    其中 $\\hat p=-i\\hbar\\,d/dx$。证明只用乘积法则，不需要谱理论。
    **The canonical commutation relation in the position representation**: for differentiable
    $f$, pointwise $[\\hat x,\\hat p]f(x)=i\\hbar\\,f(x)$ with $\\hat p=-i\\hbar\\,d/dx$.  The proof
    uses only the product rule; no spectral theory is involved. -/
theorem position_representation_ccr (hbar : ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    posOp (momOp hbar f) x - momOp hbar (posOp f) x =
      Complex.I * ((hbar : ℝ) : ℂ) * f x := by
  have hu : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hprod : HasDerivAt (fun y : ℝ => (y : ℂ) * f y) (1 * f x + (x : ℂ) * deriv f x) x :=
    hu.mul hf.hasDerivAt
  have hd : deriv (fun y : ℝ => (y : ℂ) * f y) x = 1 * f x + (x : ℂ) * deriv f x := hprod.deriv
  have hp : posOp f = fun y : ℝ => (y : ℂ) * f y := rfl
  simp only [posOp, momOp, hp, hd]
  ring

/-! ## 7. 不同方向的坐标与动量对易 / different Cartesian directions commute -/

variable {n : ℕ}

theorem Directions.cross_expectation_zero (D : Directions n H) {i j : Fin n} (hij : i ≠ j)
    (ψ : H) : ⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫ = 0 := by
  rw [D.cross_comm i j hij]
  simp

/-- 不同方向的位置与动量之间不可能出现 $i\\hbar$（$\\hbar>0$）的 CCR 期望：该对变量没有
    Heisenberg 型下界。
    No $i\\hbar$ ($\\hbar>0$) CCR expectation can occur between a position and a momentum in
    different directions: that pair carries no Heisenberg-type lower bound. -/
theorem Directions.no_ccr_across_directions (D : Directions n H) {i j : Fin n} (hij : i ≠ j)
    (ψ : H) {hbar : ℝ} (hpos : 0 < hbar) :
    ⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫ ≠ ((hbar : ℝ) : ℂ) * Complex.I := by
  rw [D.cross_expectation_zero hij ψ]
  intro h
  have hnorm : (0 : ℝ) = hbar := by
    have h2 := congrArg norm h
    simp only [norm_zero, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at h2
    rw [abs_of_nonneg hpos.le] at h2
    exact h2
  linarith

/-- 不同方向的 Robertson 界退化为 $0$：$\\sigma_{x_i}\\sigma_{p_j}\\ge0$ 不含任何 $\\hbar$ 信息。
    The Robertson bound degenerates to $0$ for different directions: the inequality
    $\\sigma_{x_i}\\sigma_{p_j}\\ge0$ carries no $\\hbar$ information. -/
theorem Directions.cross_robertson_degenerate (D : Directions n H) {i j : Fin n} (hij : i ≠ j)
    (ψ : H) :
    ‖⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫‖ ≤ 2 * stdDev (D.pos i) ψ * stdDev (D.mom j) ψ := by
  rw [D.cross_expectation_zero hij ψ, norm_zero]
  have h1 := stdDev_nonneg (D.pos i) ψ
  have h2 := stdDev_nonneg (D.mom j) ψ
  nlinarith [mul_nonneg h1 h2]

end CCR
