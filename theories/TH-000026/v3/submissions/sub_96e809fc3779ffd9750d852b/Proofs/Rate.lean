import Proofs.Barrier

/-!
# 能隙律速率的基本性质 / Basic properties of the energy-gap rate

【中文】本模块证明卡片速率
$k(x)=A\\exp\\!\\bigl(-(\\lambda-x)^2/(4\\lambda k_B T)\\bigr)$ 的下列性质：
正性；在 $x=\\lambda$ 处取前因子 $A$；上界 $k(x)\\le A$ 及等号条件；对数恒等式
$\\ln k(x)=\\ln A-B(x)/(k_B T)$；关于 $x=\\lambda$ 的对称性；以及在 $(-\\infty,\\lambda]$ 上严格递增、
在 $[\\lambda,\\infty)$ 上严格递减。这些结论只用卡片假设 $A>0$、$\\lambda>0$、$k_B>0$、$T>0$。

[English] This module proves the following properties of the card rate
$k(x)=A\\exp\\!\\bigl(-(\\lambda-x)^2/(4\\lambda k_B T)\\bigr)$: positivity; the value $A$ at
$x=\\lambda$; the upper bound $k(x)\\le A$ and its equality condition; the logarithmic identity
$\\ln k(x)=\\ln A-B(x)/(k_B T)$; symmetry about $x=\\lambda$; strict increase on
$(-\\infty,\\lambda]$ and strict decrease on $[\\lambda,\\infty)$. These conclusions use only the card
hypotheses $A>0$, $\\lambda>0$, $k_B>0$, $T>0$.
-/

namespace EnergyGapLaw

namespace EnergyGapInterface

/-- 【中文】速率严格为正：$k(x)>0$。
[English] The rate is strictly positive: $k(x)>0$. -/
theorem rate_pos (M : EnergyGapInterface) (x : ℝ) : 0 < M.rate x := by
  unfold EnergyGapInterface.rate
  exact mul_pos M.A_pos (Real.exp_pos _)

/-- 【中文】在无活化点 $x=\\lambda$ 处速率等于前因子：$k(\\lambda)=A$。
[English] At the activation-free point $x=\\lambda$ the rate equals the prefactor:
$k(\\lambda)=A$. -/
@[simp] theorem rate_lam (M : EnergyGapInterface) : M.rate M.lam = M.A := by
  unfold EnergyGapInterface.rate barrier
  simp

/-- 【中文】速率不超过前因子：$k(x)\\le A$。
[English] The rate is bounded above by the prefactor: $k(x)\\le A$. -/
theorem rate_le_prefactor (M : EnergyGapInterface) (x : ℝ) : M.rate x ≤ M.A := by
  unfold EnergyGapInterface.rate
  have hB : 0 ≤ barrier M.lam x := barrier_nonneg M.lam_pos x
  have hden : 0 < M.kB * M.T := M.kB_mul_T_pos
  have hquot : 0 ≤ barrier M.lam x / (M.kB * M.T) := div_nonneg hB hden.le
  have harg : -(barrier M.lam x / (M.kB * M.T)) ≤ 0 := by linarith
  have hexp : Real.exp (-(barrier M.lam x / (M.kB * M.T))) ≤ 1 :=
    Real.exp_le_one_iff.mpr harg
  calc M.A * Real.exp (-(barrier M.lam x / (M.kB * M.T)))
      ≤ M.A * 1 := mul_le_mul_of_nonneg_left hexp M.A_pos.le
    _ = M.A := mul_one M.A

/-- 【中文】等号条件：$k(x)=A$ 当且仅当 $x=\\lambda$。因此 $A$ 是速率在抛物线模型中的精确最大值。
[English] Equality condition: $k(x)=A$ if and only if $x=\\lambda$. Hence $A$ is the exact maximum
of the rate in the parabolic model. -/
theorem rate_eq_prefactor_iff (M : EnergyGapInterface) (x : ℝ) :
    M.rate x = M.A ↔ x = M.lam := by
  constructor
  · intro h
    have hA_ne : M.A ≠ 0 := ne_of_gt M.A_pos
    have hexp : Real.exp (-(barrier M.lam x / (M.kB * M.T))) = 1 := by
      apply mul_left_cancel₀ hA_ne
      simpa [EnergyGapInterface.rate] using h
    have harg : -(barrier M.lam x / (M.kB * M.T)) = 0 :=
      (Real.exp_eq_one_iff _).mp hexp
    have hquot : barrier M.lam x / (M.kB * M.T) = 0 := by linarith
    have hden_ne : M.kB * M.T ≠ 0 := ne_of_gt M.kB_mul_T_pos
    have hB : barrier M.lam x = 0 :=
      (div_eq_zero_iff.mp hquot).resolve_right hden_ne
    exact (barrier_eq_zero_iff M.lam_pos x).mp hB
  · intro hx
    rw [hx]
    exact rate_lam M

/-- 【中文】对数速率恒等式：$\\ln k(x)=\\ln A-B(x)/(k_B T)$。
[English] Logarithmic rate identity: $\\ln k(x)=\\ln A-B(x)/(k_B T)$. -/
theorem log_rate_eq (M : EnergyGapInterface) (x : ℝ) :
    Real.log (M.rate x) = Real.log M.A - barrier M.lam x / (M.kB * M.T) := by
  unfold EnergyGapInterface.rate
  rw [Real.log_mul (ne_of_gt M.A_pos) (ne_of_gt (Real.exp_pos _))]
  rw [Real.log_exp]
  ring

/-- 【中文】对数速率等于 `M.logRate`。
[English] The logarithmic rate equals `M.logRate`. -/
theorem log_rate_eq_logRate (M : EnergyGapInterface) (x : ℝ) :
    Real.log (M.rate x) = M.logRate x := by
  rw [log_rate_eq]
  rfl

/-- 【中文】若 $B(x)<B(y)$，则 $k(y)<k(x)$：速率关于势垒严格反序。
[English] If $B(x)<B(y)$ then $k(y)<k(x)$: the rate is strictly antitone in the barrier. -/
theorem rate_lt_of_barrier_lt (M : EnergyGapInterface) {x y : ℝ}
    (h : barrier M.lam x < barrier M.lam y) : M.rate y < M.rate x := by
  unfold EnergyGapInterface.rate
  apply mul_lt_mul_of_pos_left _ M.A_pos
  rw [Real.exp_lt_exp]
  have hden : 0 < M.kB * M.T := M.kB_mul_T_pos
  have hdiv : barrier M.lam x / (M.kB * M.T) < barrier M.lam y / (M.kB * M.T) :=
    (div_lt_div_iff_of_pos_right hden).mpr h
  linarith

/-- 【中文】$k$ 在 $(-\\infty,\\lambda]$ 上严格递增。
[English] $k$ is strictly increasing on $(-\\infty,\\lambda]$. -/
theorem rate_strictMonoOn_Iic (M : EnergyGapInterface) :
    StrictMonoOn M.rate (Set.Iic M.lam) := by
  intro x hx y hy hxy
  have hB : barrier M.lam y < barrier M.lam x :=
    barrier_strictAntiOn_Iic M.lam_pos hx hy hxy
  exact rate_lt_of_barrier_lt M (x := y) (y := x) hB

/-- 【中文】$k$ 在 $[\\lambda,\\infty)$ 上严格递减。
[English] $k$ is strictly decreasing on $[\\lambda,\\infty)$. -/
theorem rate_strictAntiOn_Ici (M : EnergyGapInterface) :
    StrictAntiOn M.rate (Set.Ici M.lam) := by
  intro x hx y hy hxy
  have hB : barrier M.lam x < barrier M.lam y :=
    barrier_strictMonoOn_Ici M.lam_pos hx hy hxy
  exact rate_lt_of_barrier_lt M hB

/-- 【中文】若 $x\\ne\\lambda$，则速率严格小于前因子：$k(x)<A$。
[English] If $x\\ne\\lambda$ then the rate is strictly below the prefactor: $k(x)<A$. -/
theorem rate_lt_prefactor_of_ne (M : EnergyGapInterface) {x : ℝ} (hx : x ≠ M.lam) :
    M.rate x < M.A := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hmono :=
      rate_strictMonoOn_Iic M (Set.mem_Iic.mpr h.le) (Set.mem_Iic.mpr le_rfl) h
    simpa [rate_lam] using hmono
  · have hanti :=
      rate_strictAntiOn_Ici M (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h
    simpa [rate_lam] using hanti

/-- 【中文】速率关于无活化点对称：$k(\\lambda-d)=k(\\lambda+d)$。
[English] The rate is symmetric about the activation-free point:
$k(\\lambda-d)=k(\\lambda+d)$. -/
theorem rate_symm (M : EnergyGapInterface) (d : ℝ) :
    M.rate (M.lam - d) = M.rate (M.lam + d) := by
  unfold EnergyGapInterface.rate
  rw [barrier_symm]

/-- 【中文】速率的反射不变性：$k(2\\lambda-x)=k(x)$。
[English] Reflection invariance of the rate: $k(2\\lambda-x)=k(x)$. -/
theorem rate_reflect (M : EnergyGapInterface) (x : ℝ) :
    M.rate (2 * M.lam - x) = M.rate x := by
  unfold EnergyGapInterface.rate
  rw [barrier_reflect]

/-- 【中文】若两个能量隙给出相同的势垒，则速率相同。
[English] If two gaps give the same barrier then the rates coincide. -/
theorem rate_eq_of_barrier_eq (M : EnergyGapInterface) {x y : ℝ}
    (h : barrier M.lam x = barrier M.lam y) : M.rate x = M.rate y := by
  unfold EnergyGapInterface.rate
  rw [h]

end EnergyGapInterface

end EnergyGapLaw
