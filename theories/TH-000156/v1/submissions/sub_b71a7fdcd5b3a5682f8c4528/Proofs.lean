/-
TH-000156 (CCR) — 正则对易关系与 Heisenberg 不确定性：证明层 / proofs layer.

本文件包含
* 第 1 节：两能级见证模型（$\\mathbb C^2$ 上的 $\\sigma_z$ 与 $\\sigma_y$），用于展示 CCR 假设
  可满足、并且下界 $\\hbar/2$ 在 $\\hbar=2$ 时被精确取到；
* 第 2–4 节：由 `Statements` 中的分量结果组装的三个主定理与非平凡性检验。
This file contains
* §1: the two-level witness model ($\\sigma_z$ and $\\sigma_y$ on $\\mathbb C^2$), exhibiting
  satisfiability of the CCR hypothesis and exact attainment of the bound $\\hbar/2$ at $\\hbar=2$;
* §2–4: the three main theorems assembled from the component results of `Statements`, plus
  nontriviality checks.
-/
import Definitions
import Statements
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.Matrix.Mul

open scoped ComplexInnerProductSpace ComplexConjugate Matrix
open ChemLean.Kernel (Dimension Quantity PhysicalConstants)

namespace CCR

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false

/-! ## 1. 两能级见证模型 / the two-level witness model -/

/-- 两维复 Hilbert 空间 $\\mathbb C^2$（$\\ell^2$ 内积）。
    The two-dimensional complex Hilbert space $\\mathbb C^2$ with the $\\ell^2$ inner product. -/
abbrev H2 : Type := EuclideanSpace ℂ (Fin 2)

/-- Pauli 矩阵 $\\sigma_z=\\mathrm{diag}(1,-1)$。
    The Pauli matrix $\\sigma_z=\\mathrm{diag}(1,-1)$. -/
noncomputable def zMat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Pauli 矩阵 $\\sigma_y$。
    The Pauli matrix $\\sigma_y$. -/
noncomputable def yMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- 位置方向的见证算符 $\\sigma_z$。
    The witness operator $\\sigma_z$ playing the role of the position direction. -/
noncomputable def zOp : H2 →L[ℂ] H2 := (Matrix.toEuclideanLin zMat).toContinuousLinearMap

/-- 动量方向的见证算符 $\\sigma_y$。
    The witness operator $\\sigma_y$ playing the role of the momentum direction. -/
noncomputable def yOp : H2 →L[ℂ] H2 := (Matrix.toEuclideanLin yMat).toContinuousLinearMap

theorem zOp_apply_zero (v : H2) : zOp v 0 = v 0 := by
  simp [zOp, zMat, Matrix.toEuclideanLin, Matrix.vecHead]

theorem zOp_apply_one (v : H2) : zOp v 1 = -v 1 := by
  simp [zOp, zMat, Matrix.toEuclideanLin, Matrix.vecHead, Matrix.vecTail]

theorem yOp_apply_zero (v : H2) : yOp v 0 = -Complex.I * v 1 := by
  simp [yOp, yMat, Matrix.toEuclideanLin, Matrix.vecHead, Matrix.vecTail]

theorem yOp_apply_one (v : H2) : yOp v 1 = Complex.I * v 0 := by
  simp [yOp, yMat, Matrix.toEuclideanLin, Matrix.vecHead, Matrix.vecTail]

/-- 归一化常数 $1/\\sqrt2=\\sqrt{1/2}$。
    The normalization constant $1/\\sqrt2=\\sqrt{1/2}$. -/
noncomputable def cR : ℝ := Real.sqrt (1 / 2)

theorem cR_sq : cR * cR = 1 / 2 := by
  rw [cR, ← sq]
  exact Real.sq_sqrt (by norm_num)

theorem cR_sq_C : ((cR : ℂ)) * ((cR : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, cR_sq]

/-- 见证态 $\\psi=(1,1)/\\sqrt2$，即 $\\sigma_x$ 的 $+1$ 本征态。
    The witness state $\\psi=(1,1)/\\sqrt2$, the $+1$ eigenvector of $\\sigma_x$. -/
noncomputable def psi : H2 := WithLp.toLp 2 (fun _ : Fin 2 => ((cR : ℝ) : ℂ))

theorem psi_ofLp : psi.ofLp = fun _ : Fin 2 => ((cR : ℝ) : ℂ) := by
  simp [psi]

theorem psi_zero : psi 0 = ((cR : ℝ) : ℂ) := congrFun psi_ofLp 0

theorem psi_one : psi 1 = ((cR : ℝ) : ℂ) := congrFun psi_ofLp 1

/-- 两维模型中的内积公式。
    The inner-product formula in the two-dimensional model. -/
theorem inner_two (u v : H2) :
    ⟪u, v⟫ = v 0 * (starRingEnd ℂ) (u 0) + v 1 * (starRingEnd ℂ) (u 1) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]

theorem inner_apply (u v : H2) (a b a' b' : ℂ) (hu0 : u 0 = a) (hu1 : u 1 = b)
    (hv0 : v 0 = a') (hv1 : v 1 = b') :
    ⟪u, v⟫ = a' * (starRingEnd ℂ) a + b' * (starRingEnd ℂ) b := by
  rw [inner_two, hu0, hu1, hv0, hv1]

theorem inner_psi_psi : ⟪psi, psi⟫ = 1 := by
  rw [inner_apply psi psi _ _ _ _ psi_zero psi_one psi_zero psi_one]
  simp only [Complex.conj_ofReal]
  rw [cR_sq_C]
  norm_num

theorem psi_norm : ‖psi‖ = 1 := by
  have h0 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) psi
  rw [inner_psi_psi] at h0
  have h2 : ((‖psi‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast
    exact h0.symm
  have h3 : ‖psi‖ ^ 2 = 1 := by exact_mod_cast h2
  nlinarith [norm_nonneg psi]

/-- 范数平方等于内积的实部。
    The squared norm is the real part of the inner product. -/
theorem norm_sq_eq_re (u : H2) : ‖u‖ ^ 2 = (⟪u, u⟫).re := by
  have h : ⟪u, u⟫ = ((‖u‖ : ℂ)) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  have h2 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ : ℂ)) ^ 2 := by
    push_cast
    ring
  rw [h, ← h2, Complex.ofReal_re]

theorem norm_sq_two (u : H2) :
    ‖u‖ ^ 2 = (u 0 * (starRingEnd ℂ) (u 0)).re + (u 1 * (starRingEnd ℂ) (u 1)).re := by
  rw [norm_sq_eq_re, inner_two]
  exact Complex.add_re _ _

/-! ### 1.1 自伴性 / self-adjointness -/

theorem zMat_isHermitian : zMat.IsHermitian := by
  show zMatᴴ = zMat
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zMat]

theorem yMat_isHermitian : yMat.IsHermitian := by
  show yMatᴴ = yMat
  ext i j
  fin_cases i <;> fin_cases j <;> simp [yMat]

theorem zOp_isSelfAdjoint : IsSelfAdjoint zOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  simpa [zOp] using Matrix.isSymmetric_toEuclideanLin_iff.mpr zMat_isHermitian

theorem yOp_isSelfAdjoint : IsSelfAdjoint yOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  simpa [yOp] using Matrix.isSymmetric_toEuclideanLin_iff.mpr yMat_isHermitian

/-! ### 1.2 一阶矩 / first moments -/

theorem mean_zOp : mean zOp psi = 0 := by
  have h0 : zOp psi 0 = ((cR : ℝ) : ℂ) := by rw [zOp_apply_zero, psi_zero]
  have h1 : zOp psi 1 = -((cR : ℝ) : ℂ) := by rw [zOp_apply_one, psi_one]
  have hz : ⟪zOp psi, psi⟫ = 0 := by
    rw [inner_apply (zOp psi) psi _ _ _ _ h0 h1 psi_zero psi_one]
    simp only [map_neg, Complex.conj_ofReal]
    ring
  rw [mean, hz]
  simp

theorem mean_yOp : mean yOp psi = 0 := by
  have h0 : yOp psi 0 = -Complex.I * ((cR : ℝ) : ℂ) := by rw [yOp_apply_zero, psi_one]
  have h1 : yOp psi 1 = Complex.I * ((cR : ℝ) : ℂ) := by rw [yOp_apply_one, psi_zero]
  have hz : ⟪yOp psi, psi⟫ = 0 := by
    rw [inner_apply (yOp psi) psi _ _ _ _ h0 h1 psi_zero psi_one]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [mean, hz]
  simp

/-! ### 1.3 方差与标准差 / variances and standard deviations -/

theorem re_real_mul_conj (r : ℝ) :
    (((r : ℂ)) * (starRingEnd ℂ) ((r : ℂ))).re = r * r := by
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem re_real_mul (r : ℝ) : (((r : ℂ)) * ((r : ℂ))).re = r * r := by
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

theorem norm_sq_zOp : ‖zOp psi‖ ^ 2 = 1 := by
  have h0 : zOp psi 0 = ((cR : ℝ) : ℂ) := by rw [zOp_apply_zero, psi_zero]
  have h1 : zOp psi 1 = -((cR : ℝ) : ℂ) := by rw [zOp_apply_one, psi_one]
  have e : (((cR : ℝ) : ℂ) * (starRingEnd ℂ) ((cR : ℝ) : ℂ)).re = cR * cR :=
    re_real_mul_conj cR
  have e2 : ((-((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (-((cR : ℝ) : ℂ))).re = cR * cR := by
    rw [show (-((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (-((cR : ℝ) : ℂ))
        = ((cR : ℝ) : ℂ) * (starRingEnd ℂ) ((cR : ℝ) : ℂ) from by
      simp only [map_neg]
      ring]
    exact e
  rw [norm_sq_two, h0, h1, e, e2]
  nlinarith [cR_sq]

theorem key_conj_Ic :
    (-Complex.I * ((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (-Complex.I * ((cR : ℝ) : ℂ))
      = ((cR : ℝ) : ℂ) * ((cR : ℝ) : ℂ) := by
  rw [show (-Complex.I * ((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (-Complex.I * ((cR : ℝ) : ℂ))
      = -((Complex.I * Complex.I) * (((cR : ℝ) : ℂ) * ((cR : ℝ) : ℂ))) from by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring]
  rw [Complex.I_mul_I]
  ring

theorem key_conj_posIc :
    (Complex.I * ((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (Complex.I * ((cR : ℝ) : ℂ))
      = ((cR : ℝ) : ℂ) * ((cR : ℝ) : ℂ) := by
  rw [show (Complex.I * ((cR : ℝ) : ℂ)) * (starRingEnd ℂ) (Complex.I * ((cR : ℝ) : ℂ))
      = -((Complex.I * Complex.I) * (((cR : ℝ) : ℂ) * ((cR : ℝ) : ℂ))) from by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    ring]
  rw [Complex.I_mul_I]
  ring

theorem norm_sq_yOp : ‖yOp psi‖ ^ 2 = 1 := by
  have h0 : yOp psi 0 = -Complex.I * ((cR : ℝ) : ℂ) := by rw [yOp_apply_zero, psi_one]
  have h1 : yOp psi 1 = Complex.I * ((cR : ℝ) : ℂ) := by rw [yOp_apply_one, psi_zero]
  have e : ((-Complex.I * ((cR : ℝ) : ℂ)) *
      (starRingEnd ℂ) (-Complex.I * ((cR : ℝ) : ℂ))).re = cR * cR := by
    rw [key_conj_Ic, re_real_mul]
  have e2 : ((Complex.I * ((cR : ℝ) : ℂ)) *
      (starRingEnd ℂ) (Complex.I * ((cR : ℝ) : ℂ))).re = cR * cR := by
    rw [key_conj_posIc, re_real_mul]
  rw [norm_sq_two, h0, h1, e, e2]
  nlinarith [cR_sq]

theorem variance_zOp : variance zOp psi = 1 := by
  have hcent : centered zOp psi = zOp psi := by
    rw [centered, mean_zOp]
    simp
  rw [variance, hcent]
  exact norm_sq_zOp

theorem variance_yOp : variance yOp psi = 1 := by
  have hcent : centered yOp psi = yOp psi := by
    rw [centered, mean_yOp]
    simp
  rw [variance, hcent]
  exact norm_sq_yOp

theorem stdDev_zOp : stdDev zOp psi = 1 := by
  rw [stdDev, variance_zOp, Real.sqrt_one]

theorem stdDev_yOp : stdDev yOp psi = 1 := by
  rw [stdDev, variance_yOp, Real.sqrt_one]

/-! ### 1.4 交换子的期望 / the commutator expectation -/

theorem commutator_psi_zero :
    (commutator zOp yOp psi).ofLp 0 = -2 * Complex.I * ((cR : ℝ) : ℂ) := by
  simp only [commutator_apply, WithLp.ofLp_sub, Pi.sub_apply, zOp_apply_zero, zOp_apply_one,
    yOp_apply_zero, yOp_apply_one, psi_zero, psi_one]
  ring

theorem commutator_psi_one :
    (commutator zOp yOp psi).ofLp 1 = -2 * Complex.I * ((cR : ℝ) : ℂ) := by
  simp only [commutator_apply, WithLp.ofLp_sub, Pi.sub_apply, zOp_apply_zero, zOp_apply_one,
    yOp_apply_zero, yOp_apply_one, psi_zero, psi_one]
  ring

/-- CCR 在该模型上以 $\\hbar=2$ 成立：$\\langle[\\sigma_z,\\sigma_y]\\rangle=2i$。
    The CCR holds in this model with $\\hbar=2$: $\\langle[\\sigma_z,\\sigma_y]\\rangle=2i$. -/
theorem commutator_expectation_sharp :
    ⟪commutator zOp yOp psi, psi⟫ = ((2 : ℝ) : ℂ) * Complex.I := by
  have hz0 : (commutator zOp yOp psi) 0 = -2 * Complex.I * ((cR : ℝ) : ℂ) :=
    commutator_psi_zero
  have hz1 : (commutator zOp yOp psi) 1 = -2 * Complex.I * ((cR : ℝ) : ℂ) :=
    commutator_psi_one
  rw [inner_apply (commutator zOp yOp psi) psi _ _ _ _ hz0 hz1 psi_zero psi_one]
  have hconj : (starRingEnd ℂ) (-2 * Complex.I * ((cR : ℝ) : ℂ))
      = 2 * Complex.I * ((cR : ℝ) : ℂ) := by
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofNat, Complex.conj_ofReal]
    ring
  rw [hconj]
  have hmain : ((cR : ℝ) : ℂ) * (2 * Complex.I * ((cR : ℝ) : ℂ)) +
      ((cR : ℝ) : ℂ) * (2 * Complex.I * ((cR : ℝ) : ℂ)) = ((2 : ℝ) : ℂ) * Complex.I := by
    rw [show ((cR : ℝ) : ℂ) * (2 * Complex.I * ((cR : ℝ) : ℂ)) +
        ((cR : ℝ) : ℂ) * (2 * Complex.I * ((cR : ℝ) : ℂ))
        = (4 * Complex.I) * (((cR : ℝ) : ℂ) * ((cR : ℝ) : ℂ)) from by ring]
    rw [cR_sq_C]
    push_cast
    ring
  exact hmain

/-! ## 2. 主定理一：Heisenberg 不确定性原理 / main theorem I -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Heisenberg 不确定性原理**（主定理）：若 $A,B$ 自伴、$\\|\\psi\\|=1$，且态上 CCR
    $\\langle[A,B]\\rangle=i\\hbar$ 成立（$\\hbar>0$），则

    1. $\\sigma_A\\sigma_B\\ge\\hbar/2$；
    2. $\\sigma_A^2$ 与 $\\sigma_B^2$ 不可能同时为零（共轭变量不能同时任意精确）；
    3. $A,B$ 没有共同本征矢量（不能共享完备的确定本征态）。

    **The Heisenberg uncertainty principle** (main theorem): for self-adjoint $A,B$, a unit
    vector $\\psi$, and the state-level CCR $\\langle[A,B]\\rangle=i\\hbar$ with $\\hbar>0$, one has
    (1) $\\sigma_A\\sigma_B\\ge\\hbar/2$; (2) $\\sigma_A^2$ and $\\sigma_B^2$ cannot both vanish;
    (3) $A$ and $B$ have no common eigenvector. -/
theorem heisenberg_uncertainty_principle {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) {ψ : H} (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hpos : 0 < hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    hbar / 2 ≤ stdDev A ψ * stdDev B ψ ∧
      ¬ (variance A ψ = 0 ∧ variance B ψ = 0) ∧
      ¬ ∃ lam mu : ℝ, A ψ = ((lam : ℝ) : ℂ) • ψ ∧ B ψ = ((mu : ℝ) : ℂ) • ψ :=
  ⟨heisenberg_of_ccr hA hB hψ hpos.le hCCR,
    no_simultaneous_sharpness hA hB hψ hpos hCCR,
    ccr_excludes_common_eigenvector hA hB hψ hpos hCCR⟩

/-- 主定理一的平方形式：$\\sigma_A^2\\sigma_B^2\\ge(\\hbar/2)^2$。
    The squared form of main theorem I: $\\sigma_A^2\\sigma_B^2\\ge(\\hbar/2)^2$. -/
theorem heisenberg_uncertainty_principle_sq {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) {ψ : H} (hψ : ‖ψ‖ = 1) {hbar : ℝ} (hpos : 0 < hbar)
    (hCCR : ⟪commutator A B ψ, ψ⟫ = ((hbar : ℝ) : ℂ) * Complex.I) :
    (hbar / 2) ^ 2 ≤ variance A ψ * variance B ψ :=
  variance_product_ge hA hB hψ hpos.le hCCR

/-! ## 3. 主定理二：正则对易关系的结构 / main theorem II -/

/-- **正则对易关系的结构**（主定理）：位置表象中 $[\\hat x,\\hat p]f(x)=i\\hbar\\,f(x)$（逐点），
    而不同笛卡尔方向的位置与动量对易，故其交换子期望为零、不可能承载 $i\\hbar$ 的 CCR。
    **The structure of the canonical commutation relation** (main theorem): in the position
    representation $[\\hat x,\\hat p]f(x)=i\\hbar\\,f(x)$ pointwise, while positions and momenta in
    different Cartesian directions commute, so their commutator expectation vanishes and cannot
    carry an $i\\hbar$ CCR. -/
theorem canonical_commutation_structure (hb : ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) {n : ℕ} (D : Directions n H) {i j : Fin n} (hij : i ≠ j)
    (ψ : H) (hpos : 0 < hb) :
    (posOp (momOp hb f) x - momOp hb (posOp f) x = Complex.I * ((hb : ℝ) : ℂ) * f x) ∧
      (⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫ = 0) ∧
      (⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫ ≠ ((hb : ℝ) : ℂ) * Complex.I) :=
  ⟨position_representation_ccr hb f x hf, D.cross_expectation_zero hij ψ,
    D.no_ccr_across_directions hij ψ hpos⟩

/-- 不同方向上 Robertson 界退化为 $0\\le 2\\sigma_{x_i}\\sigma_{p_j}$，不含 $\\hbar$。
    For different directions the Robertson bound degenerates to
    $0\\le 2\\sigma_{x_i}\\sigma_{p_j}$, carrying no $\\hbar$ information. -/
theorem canonical_commutation_structure_degenerate {n : ℕ} (D : Directions n H) {i j : Fin n}
    (hij : i ≠ j) (ψ : H) :
    ‖⟪commutator (D.pos i) (D.mom j) ψ, ψ⟫‖ ≤ 2 * stdDev (D.pos i) ψ * stdDev (D.mom j) ψ :=
  D.cross_robertson_degenerate hij ψ

/-! ## 4. 主定理三：下界可达 / main theorem III: the bound is attained -/

/-- **下界可达**（主定理）：在两能级模型上取 $\\hbar=2$，$\\sigma_z=\\sigma_y=1$，
    故 $\\sigma_z\\sigma_y=1=\\hbar/2$，Heisenberg 下界被精确取到——主定理不是空洞的，
    也不能被任何更大的常数加强。
    **The bound is attained** (main theorem): on the two-level model with $\\hbar=2$ one has
    $\\sigma_z=\\sigma_y=1$, hence $\\sigma_z\\sigma_y=1=\\hbar/2$: the Heisenberg bound is attained
    exactly, so the main theorem is not vacuous and cannot be strengthened. -/
theorem uncertainty_bound_is_sharp :
    (stdDev zOp psi * stdDev yOp psi = (2 : ℝ) / 2) ∧
      (⟪commutator zOp yOp psi, psi⟫ = ((2 : ℝ) : ℂ) * Complex.I) ∧
      ((2 : ℝ) / 2 ≤ stdDev zOp psi * stdDev yOp psi) := by
  refine ⟨?_, commutator_expectation_sharp, ?_⟩
  · rw [stdDev_zOp, stdDev_yOp]
    norm_num
  · rw [stdDev_zOp, stdDev_yOp]
    norm_num

/-- 主定理一在两能级模型上的实例化：$\\hbar=2>0$ 时下界给出 $1\\le\\sigma_z\\sigma_y$。
    Main theorem I instantiated on the two-level model: for $\\hbar=2>0$ the bound gives
    $1\\le\\sigma_z\\sigma_y$. -/
theorem heisenberg_two_level :
    (2 : ℝ) / 2 ≤ stdDev zOp psi * stdDev yOp psi :=
  heisenberg_of_ccr zOp_isSelfAdjoint yOp_isSelfAdjoint psi_norm (by norm_num)
    commutator_expectation_sharp

/-- **非平凡性检验**：CCR 假设本身可满足（$\\hbar=2>0$ 且 $\\langle[\\sigma_z,\\sigma_y]\\rangle=2i$）。
    **Nontriviality check**: the CCR hypothesis itself is satisfiable
    ($\\hbar=2>0$ and $\\langle[\\sigma_z,\\sigma_y]\\rangle=2i$). -/
theorem ccr_hypothesis_satisfiable :
    (0 : ℝ) < 2 ∧ ⟪commutator zOp yOp psi, psi⟫ = ((2 : ℝ) : ℂ) * Complex.I :=
  ⟨by norm_num, commutator_expectation_sharp⟩

/-- 所有算符取零所得的 `Directions` 实例（$n=2$）。
    The `Directions` instance at $n=2$ obtained by taking all operators to be zero. -/
def zeroDirections : Directions 2 (H := H) where
  pos := 0
  mom := 0
  pos_self := fun _ => by simp
  mom_self := fun _ => by simp
  pos_comm := fun _ _ _ => by simp [commutator]
  mom_comm := fun _ _ _ => by simp [commutator]
  cross_comm := fun _ _ _ => by simp [commutator]

/-- **非平凡性检验**：`Directions` 结构非空，故第 3 节的结构性陈述不是空假设。
    **Nontriviality check**: the `Directions` structure is inhabited, so the structural
    statements of §3 are not vacuous. -/
theorem directions_nonempty : Nonempty (Directions 2 (H := H)) :=
  ⟨zeroDirections⟩

end CCR
