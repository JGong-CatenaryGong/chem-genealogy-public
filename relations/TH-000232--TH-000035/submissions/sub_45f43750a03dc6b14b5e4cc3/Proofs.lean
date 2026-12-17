/-
  Proofs for the relation between TH-000232 (Photon-Counting Quantum Yield of a
  Single Prompt Emitting State) and TH-000035 (Quantum Yield).

  [English] The proofs establish:

  * `lumping_yield` (general form): for every finite parallel first-order
    network `N`, every distinguished open channel `i` and every `N0 > 0`, the
    left photon-counting yield with radiative rate `N.rate i` and nonradiative
    rate equal to the sum of the other channel rates equals the right yield
    `QuantumYield.quantumYield N i`;
  * `complement_lumping`: the left complement `1 - Φ` equals the total right
    yield of the other channels, a direct consequence of right conservation and
    the lumping identity;
  * `photonCount_eq_N0_mul_yield`: the left integrated photon count equals `N0`
    times the right yield of the decoded radiative channel, which is the exact
    statement of the right card's open photon-count interpretation;
  * `result` (two-channel intersection): at the decoded `Fin 2` network with
    rates `(kr, knr)` the left and right yields agree, the right conservation
    identity holds, the left complement is the right nonradiative yield, the
    left lifetime is the inverse of the right total rate, and the right
    bounds and open-channel positivity hold.

  [中文] 证明建立：

  * `lumping_yield`（一般形式）：对每个有限并联一级网络 `N`、每个指定的开放通道
    `i` 与每个 `N0 > 0`，以辐射速率 `N.rate i`、非辐射速率为其余通道速率之和代入
    左工件光子计数量子产率，等于右工件产率 `QuantumYield.quantumYield N i`；
  * `complement_lumping`：左工件的余量 `1 - Φ` 等于右工件其余通道产率之和，这是
    右守恒恒等式与合并恒等式的直接推论；
  * `photonCount_eq_N0_mul_yield`：左工件积分光子数等于 `N0` 乘以解码后右工件的
    辐射通道产率，这正是右卡片所开放的光子计数诠释的精确陈述；
  * `result`（两通道交集）：在速率为 `(kr, knr)` 的解码 `Fin 2` 网络上，左右产率
    相等，右守恒恒等式成立，左余量等于右非辐射通道产率，左寿命等于右总速率的倒数，
    且右的界与开放通道正性成立。
-/
import Definitions

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-! ## The general lumping identity -/

/-- **General lumping identity.**  Let `N` be any finite parallel first-order
network, `i` any channel with `0 < N.rate i`, and `N0 > 0`.  If the left model is
supplied with the radiative rate `kr = N.rate i` and the total nonradiative rate
`knr = Σ_{j ≠ i} N.rate j`, then the left photon-counting yield equals the right
yield `Φ_i` of the distinguished channel.  The identity is proved from the left
integral theorem `PHOTONQY.quantumYield_eq_rateRatio`; the lumping of the other
channels is exact for this observable.

  **一般合并恒等式。** 设 `N` 为任意有限并联一级网络，`i` 为满足
  `0 < N.rate i` 的通道，`N0 > 0`。若取左工件辐射速率 `kr = N.rate i`、总非辐射
  速率 `knr = Σ_{j ≠ i} N.rate j`，则左工件光子计数量子产率等于指定通道的右工件
  产率 `Φ_i`。该恒等式由左积分定理 `PHOTONQY.quantumYield_eq_rateRatio` 证明；
  对这一观测量，其余通道的合并是精确的。 -/
theorem lumping_yield {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i : ι) (N0 : ℝ)
    (hN0 : 0 < N0) (hpos : 0 < N.rate i) :
    bridgePremiseLumping N i N0 := by
  have hknr : 0 ≤ nonradiativeRate N i :=
    Finset.sum_nonneg (fun j _ => N.rate_nonneg j)
  have hsum : N.rate i + nonradiativeRate N i = QuantumYield.totalRate N := by
    rw [QuantumYield.totalRate]
    unfold nonradiativeRate
    exact Finset.add_sum_erase Finset.univ N.rate (Finset.mem_univ i)
  rw [bridgePremiseLumping, PHOTONQY.quantumYield_eq_rateRatio hN0 hpos hknr]
  unfold QuantumYield.quantumYield
  rw [hsum]

/-- **Complement lumping.**  The left complement `1 - Φ` equals the total right
yield of all channels other than the distinguished channel.  This combines the
lumping identity with right's conservation theorem
`QuantumYield.sum_quantumYield_eq_one`.

  **余量合并。** 左余量 `1 - Φ` 等于除指定通道外其余右通道产率之和。它把合并恒等式
  与右守恒定理 `QuantumYield.sum_quantumYield_eq_one` 结合。 -/
theorem complement_lumping {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i : ι) (N0 : ℝ)
    (hN0 : 0 < N0) (hpos : 0 < N.rate i) :
    (1 - PHOTONQY.quantumYield N0 (N.rate i) (nonradiativeRate N i))
      = ∑ j ∈ Finset.univ.erase i, QuantumYield.quantumYield N j := by
  rw [lumping_yield N i N0 hN0 hpos]
  have hsplit : QuantumYield.quantumYield N i
      + (∑ j ∈ Finset.univ.erase i, QuantumYield.quantumYield N j) = 1 := by
    have h := Finset.add_sum_erase (Finset.univ : Finset ι)
      (fun j => QuantumYield.quantumYield N j) (Finset.mem_univ i)
    rw [QuantumYield.sum_quantumYield_eq_one N] at h
    exact h
  linarith

/-! ## Photon count versus channel yield -/

/-- **Photon count = `N0` times the radiative-channel yield.**  This is the
exact content of interpreting right's rate-ratio `Φ_i` as a photon-count
fraction in the decoded model: the left's complete integral of the radiative
flux is `N0` times the right's radiative yield.  It discharges the right card's
definition gap (photon-count interpretation) inside the decoded model class.

  **光子数 = `N0` 乘以辐射通道产率。** 这是把右工件速率比 `Φ_i` 解读为解码模型内
  光子数份额的精确内容：左工件辐射通量的全时积分等于 `N0` 乘以右工件的辐射产率。
  它在解码模型类内消解了右卡片的定义缺口（光子计数诠释）。 -/
theorem photonCount_eq_N0_mul_yield {N0 kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    PHOTONQY.photonCount N0 kr knr
      = N0 * QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0 := by
  rw [PHOTONQY.photonCount_eq hkr hknr, twoChannelNetwork_yield_zero]
  ring

/-! ## Main result at the two-channel intersection -/

/-- **Main relation proof.**  For every admissible left parameter triple
`N0 > 0`, `kr > 0`, `knr ≥ 0`:

  1. the left photon-counting yield equals the right yield of the decoded
     radiative channel `0` (result equivalence of the same quantity);
  2. the left integrated photon count equals `N0` times that right yield;
  3. the common yield is the radiative branching fraction `kr / (kr + knr)`;
  4. the left complement `1 - Φ` equals the right yield of the decoded
     nonradiative channel `1`;
  5. the right conservation identity `Σ_i Φ_i = 1` holds on the image;
  6. the left lifetime is the reciprocal of the right total rate;
  7. the right open-channel positivity and bound `0 < Φ₀ ≤ 1` hold on the image.

  **主关系证明。** 对每个可容许左参数三元组 `N0 > 0`、`kr > 0`、`knr ≥ 0`：

  1. 左工件光子计数量子产率等于解码后辐射通道 `0` 的右工件产率（同一量的结果等价）；
  2. 左工件积分光子数等于 `N0` 乘以该右产率；
  3. 公共值是辐射分支比 `kr / (kr + knr)`；
  4. 左余量 `1 - Φ` 等于解码后非辐射通道 `1` 的右产率；
  5. 右守恒恒等式 `Σ_i Φ_i = 1` 在像上成立；
  6. 左寿命是右总速率的倒数；
  7. 右开放通道正性与界 `0 < Φ₀ ≤ 1` 在像上成立。 -/
theorem result {N0 kr knr : ℝ} (hN0 : 0 < N0) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    (PHOTONQY.quantumYield N0 kr knr
        = QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0) ∧
    (PHOTONQY.photonCount N0 kr knr
        = N0 * QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0) ∧
    (PHOTONQY.quantumYield N0 kr knr = kr / (kr + knr)) ∧
    ((1 - PHOTONQY.quantumYield N0 kr knr)
        = QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 1) ∧
    ((∑ i : Fin 2, QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) i) = 1) ∧
    (PHOTONQY.lifetime kr knr
        = (QuantumYield.totalRate (twoChannelNetwork kr knr hkr hknr))⁻¹) ∧
    (0 < QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0 ∧
      QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0 ≤ 1) := by
  have hleft : PHOTONQY.quantumYield N0 kr knr = kr / (kr + knr) :=
    PHOTONQY.quantumYield_eq_rateRatio hN0 hkr hknr
  have hzero : QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0
      = kr / (kr + knr) := twoChannelNetwork_yield_zero kr knr hkr hknr
  have hone : QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 1
      = knr / (kr + knr) := twoChannelNetwork_yield_one kr knr hkr hknr
  have hsum : (∑ i : Fin 2, QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) i)
      = 1 :=
    QuantumYield.sum_quantumYield_eq_one (twoChannelNetwork kr knr hkr hknr)
  have hlife : PHOTONQY.lifetime kr knr
      = (QuantumYield.totalRate (twoChannelNetwork kr knr hkr hknr))⁻¹ := by
    simp [PHOTONQY.lifetime, PHOTONQY.totalRate, QuantumYield.totalRate,
      twoChannelNetwork, Fin.sum_univ_two]
  have hpos : 0 < QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0 := by
    rw [hzero]
    exact div_pos hkr (by linarith)
  have hle : QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0 ≤ 1 :=
    QuantumYield.quantumYield_le_one (twoChannelNetwork kr knr hkr hknr) 0
  refine ⟨?_, ?_, hleft, ?_, hsum, hlife, ⟨hpos, hle⟩⟩
  · rw [hleft, hzero]
  · exact photonCount_eq_N0_mul_yield hkr hknr
  · rw [hleft, hone]
    field_simp
    ring

end

end ChemRelation
