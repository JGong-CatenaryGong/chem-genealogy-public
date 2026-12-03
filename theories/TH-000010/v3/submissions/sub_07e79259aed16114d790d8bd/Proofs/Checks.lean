import Proofs.Derivation
import Proofs.Properties

/-!
# 非平凡性与假设必要性检查 / Non-triviality and hypothesis-necessity checks

【中文】本模块给出：(1) 单位归一化的 kernel `PhysicalConstants` 实例（仅用于证明假设类非空，不是物理数值
断言）；(2) 主结论在具体数值上的严格不等式（非定义展开）；(3) 三条正性假设的必要性反例检查。

[English] This module provides: (1) a unit-normalized kernel `PhysicalConstants` instance (used only to show
that the hypothesis class is nonempty; it is not a claim about physical values); (2) the strict inequalities of
the main conclusion at concrete values (not definitional unfoldings); (3) necessity checks for the three
positivity hypotheses.
-/

namespace RACI

open ChemLean.Kernel

/--
【中文】单位归一化的 kernel 常数实例（$R=F=k_B=N_A=e=h=c=1$）。它只用于构造非空见证与具体检查，
不声称任何物理常数的数值。

[English] A unit-normalized kernel constants instance ($R=F=k_B=N_A=e=h=c=1$). It is used only to build
non-vacuity witnesses and concrete checks, and claims no numerical value for any physical constant.
-/
def unitConstants : PhysicalConstants := {
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num
}

/--
【中文】具体检查：$A_{nr}=k_B=T=1$ 时，势垒从 $B=0$ 升到 $B=1$ 使 $k_{nr}$ 严格下降
（$\exp(-1)<\exp(0)$）。这是主结论在具体点上的取值，不是定义恒等式。

[English] Concrete check: for $A_{nr}=k_B=T=1$, raising the barrier from $B=0$ to $B=1$ strictly lowers
$k_{nr}$ ($\exp(-1)<\exp(0)$). This is the main conclusion evaluated at concrete points, not a definitional
identity.
-/
theorem check_rate_strict_unit :
    nonradiativeRate 1 1 1 1 < nonradiativeRate 1 0 1 1 :=
  nonradiativeRate_lt_of_barrier_lt one_pos one_pos one_pos zero_lt_one

/--
【中文】具体检查：同一具体模型上量子产额严格上升。

[English] Concrete check: on the same concrete model the quantum yield strictly increases.
-/
theorem check_yield_strict_unit :
    quantumYield 1 (nonradiativeRate 1 0 1 1) < quantumYield 1 (nonradiativeRate 1 1 1 1) :=
  quantumYield_lt_of_knr_lt one_pos (nonradiativeRate_pos one_pos) check_rate_strict_unit

/--
【中文】具体检查：聚集相（$B=1$）的量子产额落在 $(0,1)$ 内。

[English] Concrete check: the quantum yield of the aggregate state ($B=1$) lies in $(0,1)$.
-/
theorem check_yield_bounds_unit :
    0 < quantumYield 1 (nonradiativeRate 1 1 1 1) ∧
    quantumYield 1 (nonradiativeRate 1 1 1 1) < 1 :=
  ⟨quantumYield_pos one_pos (nonradiativeRate_pos one_pos),
   quantumYield_lt_one one_pos (nonradiativeRate_pos one_pos)⟩

/--
【中文】假设必要性：若去掉 $A_{nr}>0$（取 $A_{nr}=0$），则两个势垒给出相同的 $k_{nr}=0$ 与相同的 $\Phi$，
主结论的严格性失效。因此 $A_{nr}>0$ 作为显式假设保留，并记入 `report.json.premise_gaps`。

[English] Hypothesis necessity: without $A_{nr}>0$ (take $A_{nr}=0$) both barriers give the same $k_{nr}=0$ and
the same $\Phi$, so the strictness of the main conclusion fails. Hence $A_{nr}>0$ is kept as an explicit
hypothesis and recorded in `report.json.premise_gaps`.
-/
theorem hypothesis_Anr_pos_essential (kr B₁ B₂ kB T : ℝ) :
    nonradiativeRate 0 B₁ kB T = nonradiativeRate 0 B₂ kB T ∧
    quantumYield kr (nonradiativeRate 0 B₁ kB T) = quantumYield kr (nonradiativeRate 0 B₂ kB T) := by
  have h : nonradiativeRate 0 B₁ kB T = nonradiativeRate 0 B₂ kB T := by
    unfold nonradiativeRate
    simp
  exact ⟨h, by rw [h]⟩

/--
【中文】假设必要性：若去掉 $k_r>0$（取 $k_r=0$），则 $\Phi=0$ 与 $k_{nr}$ 无关，严格上升失效。

[English] Hypothesis necessity: without $k_r>0$ (take $k_r=0$) one has $\Phi=0$ independently of $k_{nr}$, so
the strict increase fails.
-/
theorem hypothesis_kr_pos_essential (knr₁ knr₂ : ℝ) :
    quantumYield 0 knr₁ = quantumYield 0 knr₂ := by
  unfold quantumYield
  simp

/--
【中文】假设必要性：若温度为负（取 $k_B=1$、$T=-1$），则 $k_{nr}=\exp(B)$ 随势垒上升，主结论方向反转。
因此 $T>0$（绝对温标）作为显式假设保留，并记入 `report.json.premise_gaps`。

[English] Hypothesis necessity: for a negative temperature (take $k_B=1$, $T=-1$) one gets
$k_{nr}=\exp(B)$, which increases with the barrier, so the direction of the main conclusion is reversed.
Hence $T>0$ (absolute temperature) is kept as an explicit hypothesis and recorded in
`report.json.premise_gaps`.
-/
theorem hypothesis_T_pos_essential :
    nonradiativeRate 1 0 1 (-1) < nonradiativeRate 1 1 1 (-1) := by
  unfold nonradiativeRate
  have h₁ : (0 : ℝ) / (1 * (-1)) = 0 := by norm_num
  have h₂ : (1 : ℝ) / (1 * (-1)) = -1 := by norm_num
  rw [h₁, h₂, neg_zero, neg_neg]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr zero_lt_one) one_pos

end RACI
