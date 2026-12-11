/-
  Relation artifact — TH-000010 (RACI) × TH-000035 (QuantumYield).

  Proofs module: the technical lemmas behind the main declaration.

  关系工件 —— TH-000010（锥形交叉受限可达机制）× TH-000035（量子产率）。
  证明模块：主声明背后的技术引理。

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions

namespace ChemRelation

open scoped BigOperators

/-! ## Splitting the right-hand network at the distinguished channel / 在指定通道处分裂右侧网络 -/

/--
【中文】右侧总速率在指定通道 `i₀` 处分裂为“辐射通道速率 + 其余通道速率之和”
（`Finset.add_sum_erase`）。

[English] The right-hand total rate splits at the distinguished channel `i₀` into “the radiative
channel rate + the sum of the remaining channel rates” (`Finset.add_sum_erase`).
-/
theorem totalRate_eq_add_rest {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) :
    QuantumYield.totalRate N = radiativeRateOf N i₀ + nonradiativeRateOf N i₀ := by
  unfold QuantumYield.totalRate radiativeRateOf nonradiativeRateOf
  exact (Finset.add_sum_erase (Finset.univ : Finset ι) N.rate (Finset.mem_univ i₀)).symm

/--
【中文】`totalRate_eq_add_rest` 的展开形式（不经过符号映射定义）。

[English] The unfolded form of `totalRate_eq_add_rest` (without the symbol-map definitions).
-/
theorem totalRate_eq_rate_add_rest {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) :
    QuantumYield.totalRate N =
      N.rate i₀ + ∑ j ∈ (Finset.univ : Finset ι).erase i₀, N.rate j := by
  unfold QuantumYield.totalRate
  exact (Finset.add_sum_erase (Finset.univ : Finset ι) N.rate (Finset.mem_univ i₀)).symm

/--
【中文】右侧全部通道产率之和在指定通道处分裂：$\sum_i\Phi_i=\Phi_{i_0}+\sum_{j\neq i_0}\Phi_j$。

[English] The sum of all right-hand channel yields splits at the distinguished channel:
$\sum_i\Phi_i=\Phi_{i_0}+\sum_{j\neq i_0}\Phi_j$.
-/
theorem yield_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) :
    (∑ i : ι, QuantumYield.quantumYield N i) =
      QuantumYield.quantumYield N i₀ +
        ∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield N j :=
  (Finset.add_sum_erase (Finset.univ : Finset ι) (QuantumYield.quantumYield N)
    (Finset.mem_univ i₀)).symm

/-! ## The bridge premise turns the right channel yield into the left quantum yield
    / 桥前提把右侧通道产率变成左侧量子产额 -/

/--
【中文】**结果等价（量）。** 在桥前提下，左侧量子产额 `RACI.quantumYield kr knr` 恰好等于右侧
指定通道（辐射通道）的产率 `QuantumYield.quantumYield N i₀`。

[English] **Result equivalence (quantity).** Under the bridge premise the left quantum yield
`RACI.quantumYield kr knr` is exactly the yield `QuantumYield.quantumYield N i₀` of the
distinguished (radiative) channel of the right network.
-/
theorem quantumYield_eq_of_bridge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) (kr Anr B kB T : ℝ)
    (h : bridgePremise N i₀ kr Anr B kB T) :
    RACI.quantumYield kr (RACI.nonradiativeRate Anr B kB T) = QuantumYield.quantumYield N i₀ := by
  unfold RACI.quantumYield QuantumYield.quantumYield
  have h1 : N.rate i₀ = kr := h.1
  have h2 : (∑ j ∈ (Finset.univ : Finset ι).erase i₀, N.rate j) =
      RACI.nonradiativeRate Anr B kB T := h.2
  rw [totalRate_eq_rate_add_rest N i₀, h1, h2]

/--
【中文】在桥前提下，右侧其余通道产率之和等于左侧的非辐射份额 $k_{nr}/(k_r+k_{nr})$。

[English] Under the bridge premise the sum of the remaining right-hand channel yields equals the
left nonradiative fraction $k_{nr}/(k_r+k_{nr})$.
-/
theorem rest_quantumYield_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) (kr Anr B kB T : ℝ)
    (h : bridgePremise N i₀ kr Anr B kB T) :
    (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield N j) =
      RACI.nonradiativeRate Anr B kB T / (kr + RACI.nonradiativeRate Anr B kB T) := by
  unfold QuantumYield.quantumYield
  simp_rw [div_eq_mul_inv]
  have h1 : N.rate i₀ = kr := h.1
  have h2 : (∑ j ∈ (Finset.univ : Finset ι).erase i₀, N.rate j) =
      RACI.nonradiativeRate Anr B kB T := h.2
  rw [← Finset.sum_mul, totalRate_eq_rate_add_rest N i₀, h1, h2]

/--
【中文】**右侧 ⇒ 左侧。** 右侧主定理 `QuantumYield.sum_quantumYield_eq_one`（守恒恒等式
$\sum_i\Phi_i=1$）在桥前提下给出左侧的双通道分解恒等式
$\Phi+k_{nr}/(k_r+k_{nr})=1$（左侧 `RACI.quantumYield_add_nonradiativeFraction` 的结论，
此处由右侧定理推出）。

[English] **Right ⇒ left.** The right main theorem `QuantumYield.sum_quantumYield_eq_one`
(the conservation identity $\sum_i\Phi_i=1$) yields, under the bridge premise, the left
two-channel decomposition identity $\Phi+k_{nr}/(k_r+k_{nr})=1$ (the conclusion of the left
`RACI.quantumYield_add_nonradiativeFraction`, here derived from the right theorem).
-/
theorem left_decomposition_of_conservation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) (kr Anr B kB T : ℝ)
    (h : bridgePremise N i₀ kr Anr B kB T) :
    RACI.quantumYield kr (RACI.nonradiativeRate Anr B kB T) +
      RACI.nonradiativeRate Anr B kB T / (kr + RACI.nonradiativeRate Anr B kB T) = 1 := by
  have hcons : QuantumYield.quantumYield N i₀ +
      (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield N j) = 1 := by
    rw [← yield_split N i₀]
    exact QuantumYield.sum_quantumYield_eq_one N
  rw [← quantumYield_eq_of_bridge N i₀ kr Anr B kB T h] at hcons
  rw [rest_quantumYield_eq N i₀ kr Anr B kB T h] at hcons
  exact hcons

/-! ## Conditional composition of the two theories / 两侧理论的条件组合 -/

/--
【中文】**条件组合。** 对同一个通道指标类型上的任意两个右侧网络，辐射通道产率的严格比较等价于
其余通道产率之和的反向严格比较（两侧守恒恒等式分别给出 $\Phi_{i_0}+\sum_{j\neq i_0}\Phi_j=1$）。

[English] **Conditional composition.** For any two right-hand networks over the same channel
index type, the strict comparison of the radiative channel yield is equivalent to the reversed
strict comparison of the sum of the remaining channel yields (the two conservation identities
give $\Phi_{i_0}+\sum_{j\neq i_0}\Phi_j=1$ for each network).
-/
theorem yield_lt_iff_rest_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N₁ N₂ : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) :
    (QuantumYield.quantumYield N₁ i₀ < QuantumYield.quantumYield N₂ i₀) ↔
      ((∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield N₂ j) <
       (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield N₁ j)) := by
  have h₁ : QuantumYield.quantumYield N₁ i₀ +
      (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield N₁ j) = 1 := by
    rw [← yield_split N₁ i₀]
    exact QuantumYield.sum_quantumYield_eq_one N₁
  have h₂ : QuantumYield.quantumYield N₂ i₀ +
      (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield N₂ j) = 1 := by
    rw [← yield_split N₂ i₀]
    exact QuantumYield.sum_quantumYield_eq_one N₂
  constructor <;> intro h <;> linarith

/--
【中文】**左侧 ⇒ 右侧（机制运输）。** 左侧主定理 `RACI.raci_mechanism` 的量子产额结论经桥前提
运输成右侧词汇：聚集相网络的辐射通道产率严格大于溶液相网络的辐射通道产率。

[English] **Left ⇒ right (transport of the mechanism).** The quantum-yield conclusion of the left
main theorem `RACI.raci_mechanism` is transported through the bridge premise into the right
vocabulary: the radiative channel yield of the aggregate network is strictly larger than that of
the solution network.
-/
theorem yield_strict_of_barrier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (kr Anr kB T Bsol Bagg : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T)
    (hB : Bsol < Bagg) (i₀ : ι) (Nsol Nagg : QuantumYield.ParallelDecayNetwork ι)
    (hBsol : bridgePremise Nsol i₀ kr Anr Bsol kB T)
    (hBagg : bridgePremise Nagg i₀ kr Anr Bagg kB T) :
    QuantumYield.quantumYield Nsol i₀ < QuantumYield.quantumYield Nagg i₀ := by
  rw [← quantumYield_eq_of_bridge Nsol i₀ kr Anr Bsol kB T hBsol,
    ← quantumYield_eq_of_bridge Nagg i₀ kr Anr Bagg kB T hBagg]
  exact (RACI.raci_mechanism kr Anr kB T Bsol Bagg hkr hAnr hkB hT hB).2

/--
【中文】左侧主定理的另一条结论（$k_{nr}$ 严格更小）经桥前提与右侧守恒恒等式合成为右侧词汇：
聚集相网络其余通道产率之和严格小于溶液相网络其余通道产率之和。

[English] The other conclusion of the left main theorem ($k_{nr}$ strictly smaller) composes,
through the bridge premise and the right conservation identity, into the right vocabulary: the
sum of the remaining channel yields of the aggregate network is strictly smaller than that of the
solution network.
-/
theorem rest_strict_of_barrier {ι : Type*} [Fintype ι] [DecidableEq ι]
    (kr Anr kB T Bsol Bagg : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T)
    (hB : Bsol < Bagg) (i₀ : ι) (Nsol Nagg : QuantumYield.ParallelDecayNetwork ι)
    (hBsol : bridgePremise Nsol i₀ kr Anr Bsol kB T)
    (hBagg : bridgePremise Nagg i₀ kr Anr Bagg kB T) :
    (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield Nagg j) <
      (∑ j ∈ (Finset.univ : Finset ι).erase i₀, QuantumYield.quantumYield Nsol j) :=
  (yield_lt_iff_rest_lt Nsol Nagg i₀).mp
    (yield_strict_of_barrier kr Anr kB T Bsol Bagg hkr hAnr hkB hT hB i₀ Nsol Nagg hBsol hBagg)

/-! ## Concrete two-channel network / 具体双通道网络 -/

/--
【中文】双通道网络的辐射通道（通道 `0`）速率就是 $k_r$。

[English] The radiative channel (channel `0`) of the two-channel network has rate $k_r$.
-/
theorem twoChannelNetwork_rate_zero (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    (twoChannelNetwork kr knr hkr hknr).rate 0 = kr := by
  simp [twoChannelNetwork, twoChannelRate]

/--
【中文】双通道网络其余通道（通道 `1`）速率之和就是 $k_{nr}$。

[English] The sum of the remaining channel rates (channel `1`) of the two-channel network is
$k_{nr}$.
-/
theorem twoChannelNetwork_rest (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    (∑ j ∈ (Finset.univ : Finset (Fin 2)).erase 0, (twoChannelNetwork kr knr hkr hknr).rate j) =
      knr := by
  have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin 2))
    (twoChannelNetwork kr knr hkr hknr).rate (Finset.mem_univ 0)).symm
  have h1 : (twoChannelNetwork kr knr hkr hknr).rate 1 = knr := by
    simp [twoChannelNetwork, twoChannelRate]
  have htot : (∑ j : Fin 2, (twoChannelNetwork kr knr hkr hknr).rate j) = kr + knr := by
    rw [Fin.sum_univ_two, twoChannelNetwork_rate_zero kr knr hkr hknr, h1]
  have h0 := twoChannelNetwork_rate_zero kr knr hkr hknr
  linarith

/--
【中文】**桥前提可满足。** 由任意满足左侧正性假设的参数构造的双通道网络满足桥前提。

[English] **The bridge premise is satisfiable.** The two-channel network built from any left
parameters satisfying the positivity hypotheses satisfies the bridge premise.
-/
theorem twoChannelNetworkOf_bridge (kr Anr B kB T : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr) :
    bridgePremise (twoChannelNetworkOf kr Anr B kB T hkr hAnr) 0 kr Anr B kB T :=
  ⟨twoChannelNetwork_rate_zero kr _ hkr _,
   twoChannelNetwork_rest kr _ hkr _⟩

/-! ## The three-channel exclusion point / 三通道排除点 -/

/--
【中文】三通道网络的其余通道速率之和为 2。

[English] The sum of the remaining channel rates of the three-channel network is 2.
-/
theorem threeChannel_rest :
    (∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0, threeChannel.rate j) = 2 := by
  have hsplit := (Finset.add_sum_erase (Finset.univ : Finset (Fin 3)) threeChannel.rate
    (Finset.mem_univ 0)).symm
  have htot : (∑ j : Fin 3, threeChannel.rate j) = 3 := by
    have h1 : (∑ j : Fin 3, threeChannel.rate j) = ∑ _j : Fin 3, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      rfl
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have h0 : threeChannel.rate 0 = 1 := rfl
  linarith

/--
【中文】三通道网络的总速率为 3。

[English] The total rate of the three-channel network is 3.
-/
theorem threeChannel_totalRate : QuantumYield.totalRate threeChannel = 3 := by
  unfold QuantumYield.totalRate
  have h1 : (∑ j : Fin 3, threeChannel.rate j) = ∑ _j : Fin 3, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/--
【中文】单位参数下的左侧非辐射速率：$A_{nr}=k_B=T=1$、$B=0$ 时 $k_{nr}=1$。

[English] The left nonradiative rate at unit parameters: $k_{nr}=1$ for
$A_{nr}=k_B=T=1$ and $B=0$.
-/
theorem nonradiativeRate_unit_zero : RACI.nonradiativeRate 1 0 1 1 = 1 := by
  unfold RACI.nonradiativeRate
  simp

end ChemRelation
