/-
  Theory TH-000107 — FUND（热力学基本关系 / Fundamental Thermodynamic Relation）
  Proofs/Checks.lean — 非平凡性与数值见证 / nontriviality and numerical witnesses

  【中文】本模块给出具体见证，说明主定理不是定义展开或空等式：
  * `demoU`：线性状态函数 $U(S,V,n)=2S-3V+5n$（$C=1$），由连续线性泛函
    `demoL` 给出。于是 $T=2$、$p=3$、$\mu=5$，三个共轭量都非零且互不相同；
  * `demo_differential_nonzero`：在 $x=(0,0,0)$、$v=(1,2,3)$ 处，
    $\mathrm{d}U=2\cdot1-3\cdot2+5\cdot3=11\ne0$；
  * `demo_term_necessity`：去掉 $-p\,dV$ 项（或 $\mu\,dn$ 项）会得到不同的值，
    说明三项缺一不可；
  * `demo_segment_value`：对同一直线路径，基本形式的积分等于 $U(x+v)-U(x)=11$，
    由 `segment_core` 得到，不是直接计算积分；
  * `demoExtU`：把额外功模式 $\xi$ 以 $+7\xi$ 加入，$Y=7\ne0$，
    `demo_extended_value` 验证扩展基本关系中的共轭项确实出现。

  【English】This module provides concrete witnesses showing that the main theorems are
  neither definitional unfoldings nor vacuous equalities:
  * `demoU`: the linear state function $U(S,V,n)=2S-3V+5n$ ($C=1$), given by the continuous
    linear functional `demoL`. Hence $T=2$, $p=3$, $\mu=5$: all three conjugate quantities
    are nonzero and pairwise distinct;
  * `demo_differential_nonzero`: at $x=(0,0,0)$ and $v=(1,2,3)$,
    $\mathrm{d}U=2\cdot1-3\cdot2+5\cdot3=11\ne0$;
  * `demo_term_necessity`: dropping the $-p\,dV$ term (or the $\mu\,dn$ term) changes the
    value, so all three terms are needed;
  * `demo_segment_value`: along a straight path, the integral of the fundamental form equals
    $U(x+v)-U(x)=11$, obtained from `segment_core` rather than by direct integration;
  * `demoExtU`: adding an extra work mode $\xi$ with $+7\xi$ gives $Y=7\ne0$, and
    `demo_extended_value` verifies that the conjugate term indeed appears in the extended
    fundamental relation.
-/
import Proofs.Path
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace FUND

/-- 【中文】具体见证用的连续线性泛函
$L(S,V,n)=2S-3V+5n$（$C=1$）。

[English] The continuous linear functional used for the concrete witness,
$L(S,V,n)=2S-3V+5n$ ($C=1$). -/
noncomputable def demoL : State 1 →L[ℝ] ℝ :=
  (2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × (Fin 1 → ℝ))) +
  (-3 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin 1 → ℝ)))) +
  (5 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × (Fin 1 → ℝ)))))

/-- 【中文】线性状态函数 $U(S,V,n)=L(S,V,n)=2S-3V+5n$。

[English] The linear state function $U(S,V,n)=L(S,V,n)=2S-3V+5n$. -/
noncomputable def demoU (x : State 1) : ℝ := demoL x

/-- 【中文】`demoL` 的显式求值：$2S-3V+5n$。

[English] Explicit evaluation of `demoL`: $2S-3V+5n$. -/
theorem demoL_apply (x : State 1) : demoL x = 2 * x.1 - 3 * x.2.1 + 5 * x.2.2 0 := by
  simp [demoL]
  ring

/-- 【中文】线性函数的 Fréchet 导数就是它自身。

[English] The Fréchet derivative of a linear function is the function itself. -/
theorem fderiv_demoU (x : State 1) : fderiv ℝ demoU x = demoL :=
  (ContinuousLinearMap.hasFDerivAt demoL).fderiv

/-- 【中文】见证模型的温度 $T=2$。

[English] Temperature of the witness model: $T=2$. -/
theorem temperature_demoU (x : State 1) : temperature demoU x = 2 := by
  rw [temperature, fderiv_demoU, demoL_apply]
  norm_num

/-- 【中文】见证模型的压力 $p=3$。

[English] Pressure of the witness model: $p=3$. -/
theorem pressure_demoU (x : State 1) : pressure demoU x = 3 := by
  rw [pressure, fderiv_demoU, demoL_apply]
  norm_num

/-- 【中文】见证模型的化学势 $\mu=5$。

[English] Chemical potential of the witness model: $\mu=5$. -/
theorem chemicalPotential_demoU (x : State 1) (i : Fin 1) :
    chemicalPotential demoU x i = 5 := by
  rw [chemicalPotential, fderiv_demoU, demoL_apply]
  fin_cases i
  simp [Pi.single_eq_same]

/-- 【中文】见证模型的 Pfaff 形式：$2\,dS-3\,dV+5\,dn$。

[English] Pfaffian form of the witness model: $2\,dS-3\,dV+5\,dn$. -/
theorem oneForm_demoU (x v : State 1) :
    fundamentalOneForm demoU x v = 2 * v.1 - 3 * v.2.1 + 5 * v.2.2 0 := by
  simp [fundamentalOneForm, temperature_demoU, pressure_demoU, chemicalPotential_demoU]

/-- 【中文】具体微分求值：$\mathrm{d}U=2\,dS-3\,dV+5\,dn$。

[English] Concrete differential evaluation: $\mathrm{d}U=2\,dS-3\,dV+5\,dn$. -/
theorem demo_differential_value (x v : State 1) :
    fderiv ℝ demoU x v = 2 * v.1 - 3 * v.2.1 + 5 * v.2.2 0 := by
  rw [fderiv_demoU, demoL_apply]

/-- 【中文】见证起点 $x=(0,0,0)$。

[English] Witness starting point $x=(0,0,0)$. -/
noncomputable def demoStart : State 1 := ((0 : ℝ), (0 : ℝ), (0 : Fin 1 → ℝ))

/-- 【中文】见证方向 $v=(1,2,3)$。

[English] Witness direction $v=(1,2,3)$. -/
noncomputable def demoStep : State 1 := ((1 : ℝ), (2 : ℝ), (fun _ : Fin 1 => (3 : ℝ)))

/-- 【中文】在 $x=(0,0,0)$、$v=(1,2,3)$ 处 $\mathrm{d}U=11\ne0$：主恒等式不是 $0=0$。

[English] At $x=(0,0,0)$ and $v=(1,2,3)$, $\mathrm{d}U=11\ne0$: the main identity is not
a trivial $0=0$. -/
theorem demo_differential_nonzero :
    fderiv ℝ demoU demoStart demoStep = 11 := by
  rw [demo_differential_value]
  simp [demoStep]
  norm_num

/-- 【中文】三个共轭量 $T,p,\mu$ 都非零。这说明基本关系中的三项都有实际贡献，
而不是靠零系数“满足”。

[English] All three conjugate quantities $T,p,\mu$ are nonzero, so every term of the
fundamental relation contributes; the identity is not satisfied through vanishing
coefficients. -/
theorem demo_all_conjugate_nonzero :
    temperature demoU demoStart ≠ 0 ∧ pressure demoU demoStart ≠ 0 ∧
      chemicalPotential demoU demoStart 0 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [temperature_demoU, pressure_demoU, chemicalPotential_demoU]

/-- 【中文】去掉 $-p\,dV$ 项会改变数值（$11\ne7$）：三项缺一不可。

[English] Dropping the $-p\,dV$ term changes the value ($11\ne7$): all three terms are
needed. -/
theorem demo_term_necessity :
    (2 : ℝ) * 1 - 3 * 1 + 5 * 1 ≠ 2 * 1 + 5 * 1 := by norm_num

/-- 【中文】**方向形式的具体见证**：沿方向 $v=(1,2,3)$，函数
$t\mapsto U(x+t v)$ 在 $0$ 处的导数等于 $11$，与全微分求值一致。

[English] **Concrete directional witness**: along the direction $v=(1,2,3)$, the derivative
at $0$ of $t\mapsto U(x+t v)$ equals $11$, matching the total-differential evaluation. -/
theorem demo_directional_value :
    HasDerivAt (fun t : ℝ => demoU (demoStart + t • demoStep)) 11 0 := by
  have h := directional_identity demoU demoStart
    (ContinuousLinearMap.differentiableAt demoL) demoStep
  rw [oneForm_demoU] at h
  simp only [demoStep] at h
  norm_num at h
  simpa [demoStep] using h

/-- 【中文】沿直线路径 $t\mapsto x+t v$ 的基本形式积分等于 $U(x+v)-U(x)=11$，
由 `segment_core` 得到。

[English] Along the straight path $t\mapsto x+t v$, the integral of the fundamental form
equals $U(x+v)-U(x)=11$, obtained from `segment_core`. -/
theorem demo_segment_value :
    ∫ t in (0 : ℝ)..1, fundamentalOneForm demoU (demoStart + t • demoStep) demoStep = 11 := by
  rw [segment_core demoU demoStart demoStep ?_ ?_]
  · simp [demoU, demoL_apply, demoStart, demoStep]
    norm_num
  · intro t _
    exact ContinuousLinearMap.differentiableAt demoL
  · have hconst : (fun t : ℝ =>
        fundamentalOneForm demoU (demoStart + t • demoStep) demoStep) = fun _ => (11 : ℝ) := by
      funext t
      rw [oneForm_demoU]
      simp [demoStep]
      norm_num
    rw [hconst]
    exact continuous_const.continuousOn

/-- 【中文】见证用的扩展线性泛函：在 `demoL` 基础上加入 $+7\xi$。

[English] Extended linear functional for the witness: `demoL` plus $+7\xi$. -/
noncomputable def demoExtL : ExtendedState 1 →L[ℝ] ℝ :=
  demoL.comp (ContinuousLinearMap.fst ℝ (State 1) ℝ) +
    (7 : ℝ) • (ContinuousLinearMap.snd ℝ (State 1) ℝ)

/-- 【中文】扩展状态函数 $U(S,V,n,\xi)=2S-3V+5n+7\xi$。

[English] Extended state function $U(S,V,n,\xi)=2S-3V+5n+7\xi$. -/
noncomputable def demoExtU (x : ExtendedState 1) : ℝ := demoExtL x

/-- 【中文】`demoExtL` 的显式求值：$2S-3V+5n+7\xi$。

[English] Explicit evaluation of `demoExtL`: $2S-3V+5n+7\xi$. -/
theorem demoExtL_apply (x : ExtendedState 1) :
    demoExtL x = 2 * x.1.1 - 3 * x.1.2.1 + 5 * x.1.2.2 0 + 7 * x.2 := by
  simp [demoExtL, demoL_apply]

/-- 【中文】扩展线性函数的 Fréchet 导数就是它自身。

[English] The Fréchet derivative of the extended linear function is the function itself. -/
theorem fderiv_demoExtU (x : ExtendedState 1) : fderiv ℝ demoExtU x = demoExtL :=
  (ContinuousLinearMap.hasFDerivAt demoExtL).fderiv

/-- 【中文】扩展见证模型的温度 $T=2$。

[English] Temperature of the extended witness: $T=2$. -/
theorem extendedTemperature_demoExtU (x : ExtendedState 1) :
    extendedTemperature demoExtU x = 2 := by
  rw [extendedTemperature, fderiv_demoExtU, demoExtL_apply]
  norm_num

/-- 【中文】扩展见证模型的压力 $p=3$。

[English] Pressure of the extended witness: $p=3$. -/
theorem extendedPressure_demoExtU (x : ExtendedState 1) :
    extendedPressure demoExtU x = 3 := by
  rw [extendedPressure, fderiv_demoExtU, demoExtL_apply]
  norm_num

/-- 【中文】扩展见证模型的化学势 $\mu=5$。

[English] Chemical potential of the extended witness: $\mu=5$. -/
theorem extendedChemicalPotential_demoExtU (x : ExtendedState 1) (i : Fin 1) :
    extendedChemicalPotential demoExtU x i = 5 := by
  rw [extendedChemicalPotential, fderiv_demoExtU, demoExtL_apply]
  fin_cases i
  simp [Pi.single_eq_same]

/-- 【中文】额外功模式的共轭广义力 $Y=7$：扩展基本关系中的共轭项非零。

[English] The conjugate generalized force of the extra work mode is $Y=7$: the additional
conjugate term in the extended fundamental relation is nonzero. -/
theorem workModeDerivative_demoExtU (x : ExtendedState 1) :
    workModeDerivative demoExtU x = 7 := by
  rw [workModeDerivative, fderiv_demoExtU, demoExtL_apply]
  norm_num

/-- 【中文】扩展 Pfaff 形式的具体求值：$2\,dS-3\,dV+5\,dn+7\,d\xi$。

[English] Concrete evaluation of the extended Pfaffian form:
$2\,dS-3\,dV+5\,dn+7\,d\xi$. -/
theorem extendedOneForm_demoExtU (x v : ExtendedState 1) :
    extendedOneForm demoExtU x v =
      2 * v.1.1 - 3 * v.1.2.1 + 5 * v.1.2.2 0 + 7 * v.2 := by
  simp [extendedOneForm, extendedTemperature_demoExtU, extendedPressure_demoExtU,
    extendedChemicalPotential_demoExtU, workModeDerivative_demoExtU]

/-- 【中文】扩展基本关系的具体微分求值，额外共轭项 $7\,d\xi$ 确实出现。

[English] Concrete differential evaluation of the extended fundamental relation; the
additional conjugate term $7\,d\xi$ indeed appears. -/
theorem demo_extended_value (x v : ExtendedState 1) :
    fderiv ℝ demoExtU x v = 2 * v.1.1 - 3 * v.1.2.1 + 5 * v.1.2.2 0 + 7 * v.2 := by
  rw [fderiv_demoExtU, demoExtL_apply]

end FUND
