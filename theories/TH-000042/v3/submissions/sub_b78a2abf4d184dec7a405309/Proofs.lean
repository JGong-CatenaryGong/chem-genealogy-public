/-
  Butler–Volmer 方程（TH-000042）—— 证明层（第一部分）

  中文：指数差形式的单调性核心引理、导数、平衡点与正性引理的完整证明。
  英文：Complete proofs of the core monotonicity lemma for exponentials-difference form,
        the derivative, the equilibrium point, and the positivity lemmas.
  备注 / Remark:
        本仓库不提供本地 `lakefile`；编译时 `import Definitions` / `import Statements` 由
        平台按同一提交的文件解析，`import Proofs.Linearization` 由 `Proofs/Linearization.lean` 解析。
        The platform resolves `Definitions`/`Statements` from the submission and the submodule
        import from `Proofs/Linearization.lean`; no local lakefile is shipped.
-/
import Statements
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace ChemLean.Theory.BV

open ButlerVolmer Filter Asymptotics Metric
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

/-! ### 正性 / Positivity -/

/-- $R T > 0$。 / $R T > 0$. -/
theorem RT_pos (M : ButlerVolmer) : 0 < M.constants.R * M.T :=
  mul_pos M.constants.R_pos M.T_pos

/-- $a = \alpha_a n F/(RT) > 0$。 / $a>0$. -/
theorem anodicRate_pos (M : ButlerVolmer) : 0 < M.anodicRate := by
  unfold ButlerVolmer.anodicRate
  exact div_pos (mul_pos (mul_pos M.alphaA_pos M.n_pos) M.constants.F_pos) (RT_pos M)

/-- $c = \alpha_c n F/(RT) > 0$。 / $c>0$. -/
theorem cathodicRate_pos (M : ButlerVolmer) : 0 < M.cathodicRate := by
  unfold ButlerVolmer.cathodicRate
  exact div_pos (mul_pos (mul_pos M.alphaC_pos M.n_pos) M.constants.F_pos) (RT_pos M)

/-- $a+c>0$。 / $a+c>0$. -/
theorem rateSum_pos (M : ButlerVolmer) : 0 < M.anodicRate + M.cathodicRate :=
  add_pos (anodicRate_pos M) (cathodicRate_pos M)

/-- $j_0(a+c)>0$。 / $j_0(a+c)>0$. -/
theorem linearSlope_pos (M : ButlerVolmer) : 0 < M.j0 * (M.anodicRate + M.cathodicRate) :=
  mul_pos M.j0_pos (rateSum_pos M)

/-- 线性化斜率确为 $j_0(\alpha_a+\alpha_c)nF/(RT)$。 / The linearized slope equals
$j_0(\alpha_a+\alpha_c)nF/(RT)$. -/
theorem linearSlope_eq (M : ButlerVolmer) :
    M.j0 * (M.anodicRate + M.cathodicRate)
      = M.j0 * ((M.alphaA + M.alphaC) * M.n * M.constants.F / (M.constants.R * M.T)) := by
  unfold ButlerVolmer.anodicRate ButlerVolmer.cathodicRate
  ring

theorem anodicRate_ne_zero_aux (M : ButlerVolmer) : M.anodicRate ≠ 0 :=
  ne_of_gt (anodicRate_pos M)

theorem cathodicRate_ne_zero_aux (M : ButlerVolmer) : M.cathodicRate ≠ 0 :=
  ne_of_gt (cathodicRate_pos M)

/-! ### 核心单调性引理 / Core monotonicity lemma -/

/-- **指数差形式严格单调**（一般引理，独立于 Butler–Volmer 参数语义）：
    对 $b, c$ 与可积导数 $g$，若 $g = g(-b) + g(c)$（即导数含 $\exp(-b\eta)$ 与 $\exp(c\eta)$ 两个正项），
    则 $F(\eta) = \int_0^\eta g$ 严格递增。
    **Strict monotonicity of exponentials-difference form** (general lemma):
    if $g = \exp(-b\,\cdot) + \exp(c\,\cdot)$ then $F(\eta)=\int_0^\eta g$ is strictly increasing.

    这里使用形式 $F(\eta)=e^{c\eta}-e^{-b\eta}$ 的直接导数论证（见下）时会出现 $c>0,b>0$ 的系数混杂，
    故采用“导数严格正”的 Weierstrass 判据。
    The proof uses the derivative criterion with the positive combination of both exponentials. -/
theorem deriv_pos_of_exp_combination (M : ButlerVolmer) (η : ℝ) :
    0 < M.j0 * (M.anodicRate * Real.exp (M.anodicRate * η)
      + M.cathodicRate * Real.exp (-(M.cathodicRate * η))) :=
  mul_pos M.j0_pos
    (add_pos (mul_pos (anodicRate_pos M) (Real.exp_pos _))
      (mul_pos (cathodicRate_pos M) (Real.exp_pos _)))

/-- $j$ 的导数：$j'(\eta) = j_0\left(a e^{a\eta} + c e^{-c\eta}\right)$。
    Derivative of $j$: $j'(\eta)=j_0\left(a e^{a\eta}+c e^{-c\eta}\right)$. -/
theorem hasDerivAt_current (M : ButlerVolmer) (η : ℝ) :
    HasDerivAt M.current
      (M.j0 * (M.anodicRate * Real.exp (M.anodicRate * η)
        + M.cathodicRate * Real.exp (-(M.cathodicRate * η)))) η := by
  have h1 := ((Real.hasDerivAt_exp (M.anodicRate * η)).comp η
    (hasDerivAt_const η M.anodicRate |>.mul (hasDerivAt_id η))).const_mul M.j0
  have h2 := ((Real.hasDerivAt_exp (-(M.cathodicRate * η))).comp η
    (hasDerivAt_const η M.cathodicRate |>.mul (hasDerivAt_id η) |>.neg)).const_mul M.j0
  -- 统一函数形式：先只在函数上做 `funext`，再对导数数值 `ring`。
  -- Unify the function shapes first, then close the derivative value by `ring`.
  have hfun1 : (fun y : ℝ => M.j0 * (Real.exp ∘ HMul.hMul M.anodicRate) y)
      = fun y : ℝ => M.anodicRate * 0 + M.j0 * Real.exp (M.anodicRate * y) := by
    funext y; simp
  have hfun2 : (fun y : ℝ => M.j0 * (Real.exp ∘ (-((fun x => M.cathodicRate) * id))) y)
      = fun y : ℝ => M.j0 * Real.exp (-(M.cathodicRate * y)) := by
    funext y; simp
  have h1' : HasDerivAt (fun y : ℝ => M.j0 * Real.exp (M.anodicRate * y))
      (M.j0 * (Real.exp (M.anodicRate * η) * (0 * η + M.anodicRate * 1))) η := hfun1 ▸ h1
  have h2' : HasDerivAt (fun y : ℝ => M.j0 * Real.exp (-(M.cathodicRate * y)))
      (M.j0 * (Real.exp (-(M.cathodicRate * η)) * -(0 * id η + M.cathodicRate * 1))) η := by
    rw [hfun2] at h2; exact h2
  have h := h1'.sub h2'
  unfold ButlerVolmer.current ButlerVolmer.anodicCurrent ButlerVolmer.cathodicCurrent
  convert h using 1 <;> simp <;> ring

/-- **严格单调性**。 / **Strict monotonicity**. -/
theorem current_strictMono (M : ButlerVolmer) :
    StrictMono M.current ∧ Function.Injective M.current := by
  have hmono : StrictMono M.current := strictMono_of_hasDerivAt_pos
    (fun x => hasDerivAt_current M x) (fun x => deriv_pos_of_exp_combination M x)
  exact ⟨hmono, hmono.injective⟩

/-! ### 平衡点 / Equilibrium point -/

/-- kernel 过电位投影等于 $\eta = E - E_{\mathrm{eq}}$。 / The kernel overpotential projection equals $E-E_{\mathrm{eq}}$. -/
theorem etaOf_eq (M : ButlerVolmer) (E E_eq : ℝ) : M.etaOf E E_eq = E - E_eq := rfl

/-- **平衡点**。 / **Equilibrium point**. -/
theorem current_zero (M : ButlerVolmer) (E_eq : ℝ) :
    M.current 0 = 0 ∧ M.currentAtPotential E_eq E_eq = 0 := by
  have h0 : M.current 0 = 0 := by
    unfold ButlerVolmer.current ButlerVolmer.anodicCurrent ButlerVolmer.cathodicCurrent
    simp
  refine ⟨h0, ?_⟩
  unfold ButlerVolmer.currentAtPotential
  rw [etaOf_eq, sub_self, h0]

end

end ChemLean.Theory.BV
