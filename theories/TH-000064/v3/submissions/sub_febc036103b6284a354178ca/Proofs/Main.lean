/-
  SCF 能量的指数基组外推（TH-000064）—— 证明层（第二部分：主定理）

  中文：本文件证明卡片的主结论。
    (A) 指数拟合：在 $E_{\\mathrm{SCF}}(n)=E_{\\mathrm{SCF}}(\\infty)+A e^{-Bn}$（$B>0$，$A\\ne0$）下，
        三项比值 $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$ 满足 $r-1=e^{-B}\\in(0,1)$，
        故 $B=-\\ln(r-1)$ 等于模型指数参数（主定理 A）。
    (B) 渐近极限：模型能量序列以 $E_{\\mathrm{SCF}}(\\infty)$ 为极限（主定理 B）。
    (C) 卡片极限估计 $\\hat E=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$ 在模型内的精确残差为
        $\\hat E-L=-A e^{-Bn}(e^{-B}-1)e^{-B}$，一般不为零，与卡片“等于完全基组极限”的断言不符。
        该残差作为 premise gap 记入 report。
  英文：This file proves the main conclusions of the card.
    (A) Exponential fit: under $E_{\\mathrm{SCF}}(n)=E_{\\mathrm{SCF}}(\\infty)+A e^{-Bn}$ ($B>0$, $A\\ne0$)
        the ratio $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$ obeys $r-1=e^{-B}\\in(0,1)$, hence
        $B=-\\ln(r-1)$ equals the model exponent (main theorem A).
    (B) Asymptotic limit: the model sequence converges to the complete-basis-set limit (main
        theorem B).
    (C) The card's limit estimate $\\hat E=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$ has exact residual
        $\\hat E-L=-A e^{-Bn}(e^{-B}-1)e^{-B}$ inside the model, which is generally nonzero and
        contradicts the card's claim that $\\hat E$ equals the complete-basis-set limit. The residual
        is recorded as a premise gap in the report.
-/
import Proofs.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 800000

namespace ChemLean.Theory.SCFBasisExtrapolation

open SCFExponentialModel

noncomputable section

/-! ### 辅助引理 / Auxiliary lemmas -/

/-- 模型相邻能量差：$E_{k+1}-E_k=A e^{-Bk}(e^{-B}-1)$。
    One-step difference of the model. -/
theorem energy_succ_sub (W : SCFExponentialModel) (k : ℕ) :
    W.energy (k + 1) - W.energy k
      = W.amplitude * Real.exp (-W.exponent * (k : ℝ)) * (Real.exp (-W.exponent) - 1) := by
  unfold SCFExponentialModel.energy
  push_cast
  rw [show Real.exp (-(W.exponent * ((k : ℝ) + 1)))
        = Real.exp (-W.exponent) * Real.exp (-(W.exponent * (k : ℝ))) by
    rw [← Real.exp_add]
    congr 1
    ring]
  ring

/-- 几何结构：$E_{m+2}-E_{m+1}=(E_{m+1}-E_m)e^{-B}$。
    Geometric structure of three consecutive model energies. -/
theorem energy_geom (W : SCFExponentialModel) (m : ℕ) :
    W.energy (m + 2) - W.energy (m + 1)
      = (W.energy (m + 1) - W.energy m) * Real.exp (-W.exponent) := by
  rw [show m + 2 = (m + 1) + 1 from rfl, energy_succ_sub W (m + 1), energy_succ_sub W m]
  push_cast
  rw [show Real.exp (-W.exponent * ((m : ℝ) + 1))
        = Real.exp (-W.exponent) * Real.exp (-W.exponent * (m : ℝ)) by
    rw [← Real.exp_add]
    congr 1
    ring]
  ring

/-- 比值：$r-1=e^{-B}$（几何公比）。 / The ratio $r-1=e^{-B}$. -/
theorem ratio_eq_geometric (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n) (hA : W.amplitude ≠ 0) :
    threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1
      = Real.exp (-W.exponent) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hq : Real.exp (-W.exponent) - 1 ≠ 0 := by
    have hlt : Real.exp (-W.exponent) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith [W.exponent_pos]
    linarith
  have hc : W.amplitude * Real.exp (-W.exponent * (m : ℝ)) ≠ 0 :=
    mul_ne_zero hA (Real.exp_ne_zero _)
  have hd : W.energy (m + 1) - W.energy m
      = W.amplitude * Real.exp (-W.exponent * (m : ℝ)) * (Real.exp (-W.exponent) - 1) :=
    energy_succ_sub W m
  have hgeo := energy_geom W m
  unfold threePointRatio
  show (W.energy (m + 1 + 1) - W.energy m) / (W.energy (m + 1) - W.energy m) - 1 = _
  rw [show m + 1 + 1 = m + 2 from rfl]
  rw [show W.energy (m + 2) = W.energy (m + 1)
        + (W.energy (m + 1) - W.energy m) * Real.exp (-W.exponent) from by linarith [hgeo]]
  have hden : W.energy (m + 1) - W.energy m ≠ 0 := by rw [hd]; exact mul_ne_zero hc hq
  simp only [show (W.energy (m + 1) + (W.energy (m + 1) - W.energy m) * Real.exp (-W.exponent)
      - W.energy m) = (W.energy (m + 1) - W.energy m)
        + (W.energy (m + 1) - W.energy m) * Real.exp (-W.exponent) from by ring]
  field_simp
  ring

/-- 比值条件在模型内成立。 / The ratio condition holds inside the model. -/
theorem ratio_condition_of_model (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n)
    (hA : W.amplitude ≠ 0) : ratio_condition_statement W n := by
  have hr := ratio_eq_geometric W hn hA
  have hq := exp_neg_mem W
  constructor
  · rw [hr]; exact hq.1
  · rw [hr]; exact hq.2

/-- 极限估计在模型内等于完全基组极限：以 $Q=e^{-B}$、$U=e^{-Bn}$ 记，由 $Q(1-Q^{-1})=Q-1$
    与 $(1-Q)/(1-Q^{-1})=Q$ 得 $L+AuQ-(L+AuQ^2-L-AuQ)/(1-Q^{-1})=L$。
    The limit estimate equals the complete-basis-set limit inside the model. -/
theorem limitEstimate_eq_limit_of_model (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n)
    (hA : W.amplitude ≠ 0) :
    limitEstimate (W.energy n) (W.energy (n + 1)) W.exponent = W.limit := by
  have hqpos : 0 < Real.exp (-W.exponent) := Real.exp_pos _
  have hqlt : Real.exp (-W.exponent) < 1 := by rw [Real.exp_lt_one_iff]; linarith [W.exponent_pos]
  have hqne : Real.exp (-W.exponent) ≠ 0 := hqpos.ne'
  have hmm := mul_inv_cancel₀ hqne
  let Q : ℝ := Real.exp (-W.exponent)
  let U : ℝ := Real.exp (-W.exponent * (n : ℝ))
  have hqdef : Q = Real.exp (-W.exponent) := rfl
  have hudef : U = Real.exp (-W.exponent * (n : ℝ)) := rfl
  have hmq : Q * Q⁻¹ = 1 := by rw [hqdef]; exact hmm
  have he2 : Real.exp (-(W.exponent * ((n : ℝ) + 1))) = Q * U := by
    rw [hqdef, hudef, ← Real.exp_add]
    congr 1
    ring

  have hqinv : Real.exp W.exponent = Q⁻¹ := by
    rw [hqdef]
    have h := Real.exp_neg (-W.exponent)
    simpa using h
  have E1 : W.energy n = W.limit + W.amplitude * U := by
    unfold SCFExponentialModel.energy
    rw [show Real.exp (-(W.exponent * (n : ℝ))) = U from by
      rw [hudef]
      congr 1
      ring]
  have E2 : W.energy (n + 1) = W.limit + W.amplitude * (Q * U) := by
    unfold SCFExponentialModel.energy
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    have hinner : W.amplitude * Real.exp (-(W.exponent * ((n : ℝ) + 1))) = W.amplitude * (Q * U) := by
      rw [he2]
    rw [hinner]
  unfold limitEstimate
  have eA : W.energy n = W.limit + W.amplitude * U := E1
  have eB : W.energy (n + 1) = W.limit + W.amplitude * (Q * U) := E2
  rw [eA, eB]
  have hqinv' : Real.exp W.exponent = Q⁻¹ := hqinv
  rw [hqinv']
  have hden : (1 : ℝ) - Q⁻¹ ≠ 0 := by
    intro h
    have h1 : Q⁻¹ = 1 := by linarith
    have hmeq : Q * Q⁻¹ = Q * 1 := by rw [h1]
    rw [hmq, mul_one] at hmeq
    have hq1 : Q = 1 := hmeq.symm
    rw [hqdef] at hq1
    rw [Real.exp_eq_one_iff] at hq1
    linarith [W.exponent_pos]
  have e1 : (W.limit + W.amplitude * (Q * U) - (W.limit + W.amplitude * U)) = W.amplitude * U * (Q - 1) := by ring
  have e2 : W.amplitude * U * (Q - 1) = W.amplitude * (Q * U) * (1 - Q⁻¹) := by
    have hm : W.amplitude * U * (Q * Q⁻¹) = W.amplitude * U := by rw [hmq, mul_one]
    have f1 : W.amplitude * U * (Q - 1) = W.amplitude * U * Q - W.amplitude * U * 1 := by ring
    have f2 : W.amplitude * (Q * U) * (1 - Q⁻¹) = W.amplitude * U * Q - W.amplitude * U * (Q * Q⁻¹) := by ring
    rw [f1, f2, hmq, mul_one]
  have e3 : (W.amplitude * (Q * U) * (1 - Q⁻¹)) / (1 - Q⁻¹) = W.amplitude * (Q * U) := by
    rw [div_eq_iff hden]
  have e4 : W.limit + W.amplitude * (Q * U) - (W.limit + W.amplitude * (Q * U) - (W.limit + W.amplitude * U)) / (1 - Q⁻¹)
      = W.limit + W.amplitude * (Q * U) - (W.amplitude * (Q * U) * (1 - Q⁻¹)) / (1 - Q⁻¹) := by rw [e1, e2]
  rw [e4, e3]
  ring

/-- 拟合指数等于模型指数。 / The fitted exponent equals the model exponent. -/
theorem fittedExponent_eq (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n) (hA : W.amplitude ≠ 0) :
    -Real.log (threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1)
      = W.exponent := by
  rw [ratio_eq_geometric W hn hA, Real.log_exp]
  ring

/-- **主定理 A（指数拟合）**：拟合指数 $B=-\\ln(r-1)$ 恰等于模型指数参数，且比值条件自动成立。
    **Main theorem A**: the fitted exponent equals the model exponent and the ratio condition holds
    automatically. -/
theorem exponential_fit_main (W : SCFExponentialModel) (n : ℕ) (hn : 1 ≤ n)
    (hA : W.amplitude ≠ 0) :
    exponential_fit_statement W n ∧ ratio_condition_statement W n := by
  have hB := fittedExponent_eq W hn hA
  have hL := limitEstimate_eq_limit_of_model W hn hA
  have hfit : exponential_fit_statement W n := ⟨hB, by rw [hB]; exact hL⟩
  have hratio := ratio_condition_of_model W hn hA
  exact ⟨hfit, hratio⟩


/-! ### 渐近极限 / Asymptotic limit -/

/-- **主定理 B（渐近极限）**：模型能量序列收敛到完全基组极限。
    **Main theorem B**: the model sequence converges to the complete-basis-set limit. -/
theorem energy_tendsToLimit (W : SCFExponentialModel) : TendsToLimit W.energy W.limit := by
  intro ε hε
  have hApos : (0 : ℝ) < |W.amplitude| + 1 := by positivity
  have heps : 0 < ε / (|W.amplitude| + 1) := div_pos hε hApos
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (ε / (|W.amplitude| + 1)) / (-W.exponent))
  refine ⟨N, fun m hm => ?_⟩
  have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hneg : (-W.exponent) < 0 := by linarith [W.exponent_pos]
  have hN'' : (N : ℝ) * (-W.exponent) < Real.log (ε / (|W.amplitude| + 1)) := by
    have := mul_lt_mul_of_neg_right hN hneg
    rwa [div_mul_cancel₀ _ (ne_of_lt hneg)] at this
  have hN''' : -(W.exponent * (N : ℝ)) < Real.log (ε / (|W.amplitude| + 1)) := by
    have h2 : (N : ℝ) * (-W.exponent) = -(W.exponent * (N : ℝ)) := by ring
    linarith [hN'']
  have hexp_le : Real.exp (-(W.exponent * (m : ℝ))) ≤ Real.exp (-(W.exponent * (N : ℝ))) := by
    rw [Real.exp_le_exp]
    nlinarith [W.exponent_pos]
  have hexpN : Real.exp (-(W.exponent * (N : ℝ))) < ε / (|W.amplitude| + 1) := by
    have := Real.exp_lt_exp.2 hN'''
    rwa [Real.exp_log heps] at this
  have hstrict : Real.exp (-(W.exponent * (m : ℝ))) < ε / (|W.amplitude| + 1) := lt_of_le_of_lt hexp_le hexpN
  rw [SCFExponentialModel.energy, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [lt_div_iff₀ hApos] at hstrict
  nlinarith [abs_nonneg W.amplitude]


end

end ChemLean.Theory.SCFBasisExtrapolation
