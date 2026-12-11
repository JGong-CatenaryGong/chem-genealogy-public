/-
  Relation artifact — TH-000010 (RACI) × TH-000035 (QuantumYield).

  Definitions module: the symbol map and the explicit bridge premise between the two endpoints.

  关系工件 —— TH-000010（锥形交叉受限可达机制）× TH-000035（量子产率）。
  定义模块：两侧的符号映射与显式桥前提。

  【中文】候选空间是“右侧有限并联一阶衰变网络 `QuantumYield.ParallelDecayNetwork ι` 中，
  某个指定通道 `i₀` 被读作左侧的辐射通道，其余全部通道被合并读作左侧的非辐射通道”。
  符号映射由两个显式定义给出：
  * `ChemRelation.radiativeRateOf N i₀`：`N.rate i₀`，即左侧的辐射速率 $k_r$；
  * `ChemRelation.nonradiativeRateOf N i₀`：$\sum_{j\neq i_0} k_j$，即左侧的非辐射速率 $k_{nr}$。
  桥前提 `ChemRelation.bridgePremise` 进一步要求这个合并后的非辐射速率恰好等于左侧的
  Arrhenius 形式 $A_{nr}\exp(-B/(k_BT))$；它是主声明 `ChemRelation.Result` 的显式假设，
  不是任一卡片的内容，也不藏在任何定义里。`ChemRelation.twoChannelNetwork` 给出满足该前提的
  具体网络，`ChemRelation.threeChannel` 给出不满足该前提的反例网络。

  [English] The candidate space is “a finite parallel first-order decay network
  `QuantumYield.ParallelDecayNetwork ι` of the right endpoint in which one distinguished channel
  `i₀` is read as the left radiative channel and all remaining channels are lumped into the left
  nonradiative channel”. The symbol map is given by two explicit definitions:
  * `ChemRelation.radiativeRateOf N i₀`: `N.rate i₀`, i.e. the left radiative rate $k_r$;
  * `ChemRelation.nonradiativeRateOf N i₀`: $\sum_{j\neq i_0} k_j$, i.e. the left nonradiative
    rate $k_{nr}$.
  The bridge premise `ChemRelation.bridgePremise` additionally requires this lumped nonradiative
  rate to equal the left Arrhenius form $A_{nr}\exp(-B/(k_BT))$; it is an explicit hypothesis of
  the main declaration `ChemRelation.Result`, is not part of either card and is hidden in no
  definition. `ChemRelation.twoChannelNetwork` is a concrete network satisfying it and
  `ChemRelation.threeChannel` is a concrete network violating it.

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open scoped BigOperators

/-! ## Symbol map / 符号映射 -/

/--
【中文】符号映射（右侧 → 左侧）：右侧网络中指定通道 `i₀` 的速率读作左侧的辐射速率 $k_r$。

[English] Symbol map (right → left): the rate of the distinguished channel `i₀` of the right
network is read as the left radiative rate $k_r$.
-/
noncomputable def radiativeRateOf {ι : Type*} [Fintype ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) : ℝ :=
  N.rate i₀

/--
【中文】符号映射（右侧 → 左侧）：右侧网络中除 `i₀` 以外全部通道速率之和读作左侧的非辐射速率
$k_{nr}$（并联一阶通道的合并）。

[English] Symbol map (right → left): the sum of the rates of all channels other than `i₀` is read
as the left nonradiative rate $k_{nr}$ (lumping of parallel first-order channels).
-/
noncomputable def nonradiativeRateOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) : ℝ :=
  ∑ j ∈ (Finset.univ : Finset ι).erase i₀, N.rate j

/-! ## Bridge premise / 桥前提 -/

/--
【中文】**桥前提。** 右侧网络 `N` 的指定通道 `i₀` 是左侧的辐射通道（速率 $k_r$），其余全部通道
的速率之和等于左侧在可达势垒 `B` 处的非辐射速率 $A_{nr}\exp(-B/(k_BT))$。该前提把左侧的
“辐射／非辐射双通道模型”识别为右侧“有限并联一阶网络”的一个实例；它不是任一卡片的内容，
作为 `ChemRelation.Result` 的显式假设保留。

[English] **Bridge premise.** The distinguished channel `i₀` of the right network `N` is the left
radiative channel (rate $k_r$) and the sum of the rates of all remaining channels equals the left
nonradiative rate $A_{nr}\exp(-B/(k_BT))$ at access barrier `B`. The premise identifies the left
“radiative / nonradiative two-channel model” with an instance of the right “finite parallel
first-order network”; it is not part of either card and is kept as an explicit hypothesis of
`ChemRelation.Result`.
-/
def bridgePremise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i₀ : ι) (kr Anr B kB T : ℝ) : Prop :=
  radiativeRateOf N i₀ = kr ∧
    nonradiativeRateOf N i₀ = RACI.nonradiativeRate Anr B kB T

/-! ## Concrete networks of the candidate space / 候选空间内的具体网络 -/

/--
【中文】双通道速率向量：通道 `0` 为辐射通道（速率 `kr`），通道 `1` 为非辐射通道（速率 `knr`）。

[English] Two-channel rate vector: channel `0` is the radiative channel (rate `kr`) and channel
`1` the nonradiative channel (rate `knr`).
-/
noncomputable def twoChannelRate (kr knr : ℝ) (i : Fin 2) : ℝ :=
  if i.val = 0 then kr else knr

/--
【中文】双通道并联一阶网络：右侧 `QuantumYield.ParallelDecayNetwork (Fin 2)` 的具体实例，
由左侧的两个速率 $k_r>0$、$k_{nr}\ge 0$ 构造。它是桥前提的具体见证来源。

[English] A two-channel parallel first-order network: a concrete instance of the right
`QuantumYield.ParallelDecayNetwork (Fin 2)` built from the two left rates $k_r>0$ and
$k_{nr}\ge 0$. It is the source of the concrete witness of the bridge premise.
-/
noncomputable def twoChannelNetwork (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    QuantumYield.ParallelDecayNetwork (Fin 2) where
  rate := twoChannelRate kr knr
  rate_nonneg := by
    intro i
    unfold twoChannelRate
    split_ifs
    · exact le_of_lt hkr
    · exact hknr
  total_pos := by
    have hsum : (∑ i : Fin 2, twoChannelRate kr knr i) = kr + knr := by
      rw [Fin.sum_univ_two]
      have h0 : twoChannelRate kr knr 0 = kr := by simp [twoChannelRate]
      have h1 : twoChannelRate kr knr 1 = knr := by simp [twoChannelRate]
      rw [h0, h1]
    rw [hsum]
    linarith

/--
【中文】由左侧参数直接构造的双通道网络：辐射通道速率 $k_r$，非辐射通道速率
$A_{nr}\exp(-B/(k_BT))$。它是桥前提 `ChemRelation.bridgePremise` 的具体见证。

[English] The two-channel network built directly from the left parameters: radiative channel
rate $k_r$ and nonradiative channel rate $A_{nr}\exp(-B/(k_BT))$. It is the concrete witness of
the bridge premise `ChemRelation.bridgePremise`.
-/
noncomputable def twoChannelNetworkOf (kr Anr B kB T : ℝ) (hkr : 0 < kr) (hAnr : 0 < Anr) :
    QuantumYield.ParallelDecayNetwork (Fin 2) :=
  twoChannelNetwork kr (RACI.nonradiativeRate Anr B kB T) hkr
    (le_of_lt (RACI.nonradiativeRate_pos hAnr))

/--
【中文】三通道网络（三个通道速率全为 1）。它用于说明桥前提不是自动成立的：把通道 `0` 读作
辐射通道时，其余两个通道的速率之和为 2，而任意一组左侧参数给出的非辐射速率若不等于 2，
桥前提就不成立。

[English] A three-channel network (all three rates equal to 1). It shows that the bridge premise
is not automatic: reading channel `0` as the radiative channel, the sum of the remaining two
rates is 2, so the bridge premise fails for every left parameter set whose nonradiative rate is
not 2.
-/
noncomputable def threeChannel : QuantumYield.ParallelDecayNetwork (Fin 3) where
  rate := fun _ => 1
  rate_nonneg := by
    intro _
    norm_num
  total_pos := by
    have hsum : (∑ _j : Fin 3, (1 : ℝ)) = 3 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    change 0 < ∑ j : Fin 3, (1 : ℝ)
    rw [hsum]
    norm_num

end ChemRelation
