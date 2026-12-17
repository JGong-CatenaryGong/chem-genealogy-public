/-
  Main declarations for the relation between TH-000232 (Photon-Counting Quantum
  Yield of a Single Prompt Emitting State) and TH-000035 (Quantum Yield).

  [English] `ChemRelation.Result` states the result equivalence on the decoded
  two-channel intersection: for every admissible left triple `(N0, kr, knr)` the
  left photon-counting yield equals the right yield of the decoded radiative
  channel, the left integrated photon count is `N0` times that right yield, the
  common value is `kr / (kr + knr)`, the left complement is the right
  nonradiative-channel yield, right conservation holds on the image, the left
  lifetime is the reciprocal of the right total rate, and the right open-channel
  bound holds.  The boundary lemmas isolate what lies strictly outside the
  intersection: the right model class admits a network with a closed (zero-rate)
  radiative channel, whose yield `0` is not attained by any admissible left
  parameter; the left model class, in turn, carries population dynamics, a
  photon-count integral and a lifetime that the right rate-ratio formalization
  does not define.  The concrete witnesses instantiate the main result at
  `(N0, kr, knr) = (2, 3, 5)`, at the pure-radiative boundary `(kr, knr) = (3, 0)`
  (where the right's optional kernel bridge premise fails), and at a three-channel
  right network whose two nonradiative channels `(2, 3)` are lumped into the
  left's total nonradiative rate `5`.

  [中文] `ChemRelation.Result` 陈述解码两通道交集上的结果等价：对每个可容许左三元组
  `(N0, kr, knr)`，左光子计数量子产率等于解码后辐射通道的右产率，左积分光子数等于
  `N0` 乘以该右产率，公共值为 `kr / (kr + knr)`，左余量等于右非辐射通道产率，右守恒
  在像上成立，左寿命等于右总速率的倒数，且右开放通道界成立。边界引理分离出交集之外
  的内容：右模型类允许一个辐射通道关闭（速率为零）的网络，其产率 `0` 不由任何可容许
  左参数达到；反之，左模型类带有右速率比形式化未定义的布居动力学、光子数积分与寿命。
  具体见证分别实例化主结果于 `(N0, kr, knr) = (2, 3, 5)`、纯辐射边界
  `(kr, knr) = (3, 0)`（此处右工件的可选 kernel 桥前提失败），以及一个三通道右网络，
  其两条非辐射通道 `(2, 3)` 被合并为左工件的总非辐射速率 `5`。
-/
import Proofs

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-- **Main declaration `ChemRelation.Result`.**  Result equivalence of the
radiative-channel quantum yield between the left photon-counting theory and the
right rate-ratio theory, on the decoded two-channel intersection.

  **主声明 `ChemRelation.Result`。** 在解码两通道交集上，左光子计数理论与右速率比
  理论的辐射通道量子产率的结果等价。 -/
theorem Result {N0 kr knr : ℝ} (hN0 : 0 < N0) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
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
      QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0 ≤ 1) :=
  result hN0 hkr hknr

/-! ## Compatibility and exclusion boundaries -/

/-- **Right-only closed channel.**  A right-hand two-channel network with rates
`(0, 1)`: the designated radiative channel is closed.  It is a legitimate
`QuantumYield.ParallelDecayNetwork` (nonnegative rates, positive total `1`), but
it is not in the image of any admissible left parameter, because the left card
requires `kr > 0`.

  **右工件独有的关闭通道。** 速率为 `(0, 1)` 的右两通道网络：指定辐射通道关闭。
  它是合法的 `QuantumYield.ParallelDecayNetwork`（非负速率、总速率 `1` 为正），
  但不在任何可容许左参数的像中，因为左卡片要求 `kr > 0`。 -/
def closedChannel : QuantumYield.ParallelDecayNetwork (Fin 2) where
  rate := fun i : Fin 2 => if i = 0 then 0 else 1
  rate_nonneg := by
    intro i
    fin_cases i <;> simp
  total_pos := by
    simp [Fin.sum_univ_two]

theorem closedChannel_yield_zero :
    QuantumYield.quantumYield closedChannel 0 = 0 := by
  simp [QuantumYield.quantumYield, QuantumYield.totalRate, closedChannel,
    Fin.sum_univ_two]

theorem closedChannel_yield_one :
    QuantumYield.quantumYield closedChannel 1 = 1 := by
  simp [QuantumYield.quantumYield, QuantumYield.totalRate, closedChannel,
    Fin.sum_univ_two]

/-- Right conservation still holds at the closed-channel network: `Φ₀ + Φ₁ = 1`
with `Φ₀ = 0`, `Φ₁ = 1`.

  **关闭通道网络上右守恒仍成立：** `Φ₀ + Φ₁ = 1`，其中 `Φ₀ = 0`、`Φ₁ = 1`。 -/
theorem closedChannel_conservation :
    (∑ i : Fin 2, QuantumYield.quantumYield closedChannel i) = 1 ∧
    QuantumYield.quantumYield closedChannel 0 = 0 ∧
    QuantumYield.quantumYield closedChannel 1 = 1 :=
  ⟨QuantumYield.sum_quantumYield_eq_one closedChannel, closedChannel_yield_zero,
    closedChannel_yield_one⟩

/-- **Exclusion boundary (value).**  The right yield `0` of the closed channel is
not attained by any admissible left parameter: every left value is
`kr / (kr + knr) > 0`.  Hence the two model classes are distinguishable outside
the open-radiative-channel intersection.

  **排除边界（数值）。** 关闭通道的右产率 `0` 不由任何可容许左参数达到：每个左值
  都是 `kr / (kr + knr) > 0`。因此两模型类在辐射通道开放的支撑交集之外是可区分的。 -/
theorem closedChannel_not_in_left_image :
    ¬ ∃ (N0 kr knr : ℝ), 0 < N0 ∧ 0 < kr ∧ 0 ≤ knr ∧
      PHOTONQY.quantumYield N0 kr knr = QuantumYield.quantumYield closedChannel 0 := by
  rintro ⟨N0, kr, knr, hN0, hkr, hknr, heq⟩
  have hleft : PHOTONQY.quantumYield N0 kr knr = kr / (kr + knr) :=
    PHOTONQY.quantumYield_eq_rateRatio hN0 hkr hknr
  have hright : QuantumYield.quantumYield closedChannel 0 = 0 := closedChannel_yield_zero
  rw [hleft, hright] at heq
  have hpos : 0 < kr / (kr + knr) := div_pos hkr (by linarith)
  linarith

/-- **Right open-channel criterion at the closed channel.**  The right theorem
`QuantumYield.quantumYield_pos_iff` gives `¬ 0 < Φ₀` exactly when the channel
rate is zero, which the left model cannot express for its radiative channel.

  **关闭通道处的右开放通道判据。** 右定理
  `QuantumYield.quantumYield_pos_iff` 表明当且仅当通道速率为零时 `¬ 0 < Φ₀`，
  而左模型对其辐射通道无法表达这种情况。 -/
theorem closedChannel_not_positive :
    ¬ (0 < QuantumYield.quantumYield closedChannel 0) ∧
    closedChannel.rate 0 = 0 := by
  have hiff := QuantumYield.quantumYield_pos_iff closedChannel 0
  have hrate : closedChannel.rate 0 = 0 := by simp [closedChannel]
  refine ⟨?_, hrate⟩
  rw [hiff, hrate]
  norm_num

namespace Witness

/-- Concrete decoded two-channel network with `(kr, knr) = (3, 5)`: rates
`(3, 5)`, total rate `8`, radiative yield `3/8` and nonradiative yield `5/8`.

  具体解码两通道网络 `(kr, knr) = (3, 5)`：速率 `(3, 5)`，总速率 `8`，辐射产率
  `3/8`，非辐射产率 `5/8`。 -/
def n35 : QuantumYield.ParallelDecayNetwork (Fin 2) :=
  twoChannelNetwork 3 5 (by norm_num) (by norm_num)

theorem n35_rate_zero : n35.rate 0 = 3 := by
  simp [n35]

theorem n35_rate_one : n35.rate 1 = 5 := by
  simp [n35]

theorem n35_totalRate : QuantumYield.totalRate n35 = 8 := by
  rw [n35, twoChannelNetwork_totalRate]
  norm_num

theorem n35_yield_zero : QuantumYield.quantumYield n35 0 = 3 / 8 := by
  rw [n35, twoChannelNetwork_yield_zero]
  norm_num

theorem n35_yield_one : QuantumYield.quantumYield n35 1 = 5 / 8 := by
  rw [n35, twoChannelNetwork_yield_one]
  norm_num

theorem n35_sum : (∑ i : Fin 2, QuantumYield.quantumYield n35 i) = 1 := by
  rw [Fin.sum_univ_two, n35_yield_zero, n35_yield_one]
  norm_num

theorem left_yield : PHOTONQY.quantumYield 2 3 5 = 3 / 8 := by
  rw [PHOTONQY.quantumYield_eq_rateRatio (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem left_photonCount : PHOTONQY.photonCount 2 3 5 = 3 / 4 := by
  rw [PHOTONQY.photonCount_eq (by norm_num) (by norm_num)]
  norm_num

theorem left_lifetime : PHOTONQY.lifetime 3 5 = 1 / 8 := by
  simp [PHOTONQY.lifetime, PHOTONQY.totalRate]
  norm_num

/-- **Non-empty concrete witness for the main declaration.**  At
`(N0, kr, knr) = (2, 3, 5)` the decoded network is `n35`; the left yield is
`3/8`, the right radiative yield is `3/8`, the right nonradiative yield is
`5/8 = 1 - 3/8`, the right yields sum to `1`, the left photon count is
`3/4 = 2 * (3/8)`, the left lifetime is `1/8 = 1 / totalRate`, and the right
open-channel value lies in `(0, 1]`.

  **主声明的非空具体见证。** 在 `(N0, kr, knr) = (2, 3, 5)` 处，解码网络为 `n35`；
  左产率 `3/8`，右辐射产率 `3/8`，右非辐射产率 `5/8 = 1 - 3/8`，右产率和为 `1`，
  左光子数 `3/4 = 2 * (3/8)`，左寿命 `1/8 = 1 / totalRate`，右开放通道值落在
  `(0, 1]` 内。 -/
theorem witness_Result :
    PHOTONQY.quantumYield 2 3 5 = QuantumYield.quantumYield n35 0 ∧
    QuantumYield.quantumYield n35 0 = 3 / 8 ∧
    QuantumYield.quantumYield n35 1 = 5 / 8 ∧
    (1 - PHOTONQY.quantumYield 2 3 5) = QuantumYield.quantumYield n35 1 ∧
    (∑ i : Fin 2, QuantumYield.quantumYield n35 i) = 1 ∧
    PHOTONQY.photonCount 2 3 5 = 3 / 4 ∧
    PHOTONQY.lifetime 3 5 = 1 / 8 ∧
    (0 < QuantumYield.quantumYield n35 0 ∧
      QuantumYield.quantumYield n35 0 ≤ 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    Result (N0 := 2) (kr := 3) (knr := 5) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, n35_yield_zero, n35_yield_one, ?_, n35_sum,
    left_photonCount, left_lifetime, ?_⟩
  · simpa [n35] using h1
  · simpa [n35, left_yield, n35_yield_one] using h4
  · simpa [n35, n35_yield_zero] using h7

/-- **Pure-radiative boundary witness** `(kr, knr) = (3, 0)`.  The left yield is
`1`, the decoded right radiative yield is `1`, the nonradiative yield is `0`, the
right yields sum to `1`; the right's optional kernel bridge premise
`∀ i, 0 < rate i` fails because the nonradiative rate is zero, showing that the
relation does not depend on that kernel bridge.

  **纯辐射边界见证** `(kr, knr) = (3, 0)`。左产率为 `1`，解码后右辐射产率为 `1`，
  非辐射产率为 `0`，右产率和为 `1`；右工件的可选 kernel 桥前提
  `∀ i, 0 < rate i` 因非辐射速率为零而失败，表明该关系不依赖这一 kernel 桥。 -/
def n30 : QuantumYield.ParallelDecayNetwork (Fin 2) :=
  twoChannelNetwork 3 0 (by norm_num) (by norm_num)

theorem n30_yield_zero : QuantumYield.quantumYield n30 0 = 1 := by
  rw [n30, twoChannelNetwork_yield_zero]
  norm_num

theorem n30_yield_one : QuantumYield.quantumYield n30 1 = 0 := by
  rw [n30, twoChannelNetwork_yield_one]
  norm_num

theorem n30_not_strictly_positive :
    ¬ (∀ i : Fin 2, 0 < n30.rate i) := by
  intro h
  have h1 : 0 < n30.rate 1 := h 1
  have hzero : n30.rate 1 = 0 := by
    simp [n30]
  linarith

theorem witness_boundary_radiative :
    PHOTONQY.quantumYield 2 3 0 = QuantumYield.quantumYield n30 0 ∧
    QuantumYield.quantumYield n30 0 = 1 ∧
    QuantumYield.quantumYield n30 1 = 0 ∧
    ¬ (∀ i : Fin 2, 0 < n30.rate i) := by
  obtain ⟨h1, -, -, -, -, -, -⟩ :=
    Result (N0 := 2) (kr := 3) (knr := 0) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, n30_yield_zero, n30_yield_one, n30_not_strictly_positive⟩
  simpa [n30] using h1

/-- **Three-channel network** with rates `(3, 2, 3)`: channels `1` and `2` are
the nonradiative channels, with total nonradiative rate `2 + 3 = 5`.  Lumping
them into the left's single nonradiative rate `5` reproduces the radiative yield
`3/8`; this exhibits the general lumping identity beyond two channels.

  **三通道网络** 速率为 `(3, 2, 3)`：通道 `1` 与 `2` 为非辐射通道，总非辐射速率
  `2 + 3 = 5`。把它们合并为左工件的单一非辐射速率 `5` 后，辐射产率仍为 `3/8`；
  这展示了超越两通道的一般合并恒等式。 -/
def threeChannel : QuantumYield.ParallelDecayNetwork (Fin 3) where
  rate := fun i : Fin 3 => if i = 0 then 3 else if i = 1 then 2 else 3
  rate_nonneg := by
    intro i
    fin_cases i <;> norm_num
  total_pos := by
    simp [Fin.sum_univ_three]
    norm_num

theorem threeChannel_rate_zero : threeChannel.rate 0 = 3 := by
  simp [threeChannel]

theorem threeChannel_yield_zero : QuantumYield.quantumYield threeChannel 0 = 3 / 8 := by
  simp [QuantumYield.quantumYield, QuantumYield.totalRate, threeChannel,
    Fin.sum_univ_three]
  norm_num

theorem threeChannel_nonradiative_zero : nonradiativeRate threeChannel 0 = 5 := by
  have h : (Finset.univ : Finset (Fin 3)).erase (0 : Fin 3) = ({1, 2} : Finset (Fin 3)) := by
    ext j
    fin_cases j <;> simp
  rw [nonradiativeRate, h]
  norm_num [threeChannel]

/-- **General lumping witness.**  On the three-channel network the general
lumping identity `ChemRelation.lumping_yield` gives
`PHOTONQY.quantumYield 2 3 5 = QuantumYield.quantumYield threeChannel 0`, so the
left two-channel result also computes the radiative yield of a three-channel
right network.

  **一般合并见证。** 在三通道网络上，一般合并恒等式 `ChemRelation.lumping_yield`
  给出 `PHOTONQY.quantumYield 2 3 5 = QuantumYield.quantumYield threeChannel 0`，
  因此左两通道结果也能计算三通道右网络的辐射产率。 -/
theorem witness_lumping_three :
    PHOTONQY.quantumYield 2 3 5 = QuantumYield.quantumYield threeChannel 0 := by
  have h := lumping_yield threeChannel 0 2 (by norm_num) (by simp [threeChannel])
  unfold bridgePremiseLumping at h
  rw [threeChannel_rate_zero, threeChannel_nonradiative_zero] at h
  exact h

/-- **Left main theorem at the witness.**  Instantiates the left primary theorem
`PHOTONQY.quantumYield_from_population` at `(N0, kr, knr) = (2, 3, 5)` and
extracts the photon count `3/4`, yield `3/8` and lifetime `1/8`; these are the
left-hand values identified by `ChemRelation.Result`.

  **见证处的左主定理。** 把左主定理 `PHOTONQY.quantumYield_from_population` 实例化于
  `(N0, kr, knr) = (2, 3, 5)`，取出光子数 `3/4`、产率 `3/8` 和寿命 `1/8`；这些
  正是 `ChemRelation.Result` 所识别的左值。 -/
theorem witness_left_main :
    PHOTONQY.photonCount 2 3 5 = 2 * 3 / (3 + 5) ∧
    PHOTONQY.quantumYield 2 3 5 = 3 / (3 + 5) ∧
    PHOTONQY.lifetime 3 5 = (3 + 5)⁻¹ := by
  obtain ⟨-, -, -, hlife, hphot, hqy, -, -, -⟩ :=
    PHOTONQY.quantumYield_from_population (N0 := 2) (kr := 3) (knr := 5)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hphot, hqy, hlife⟩

/-- **Right main theorem at the witness.**  Instantiates the right primary theorem
`QuantumYield.quantum_yield_theorem` at the decoded network `n35 = (3, 5)`:
conservation, the interval bound and the open-channel criterion.

  **见证处的右主定理。** 把右主定理 `QuantumYield.quantum_yield_theorem` 实例化于
  解码网络 `n35 = (3, 5)`：守恒、区间界与开放通道判据。 -/
theorem witness_right_main :
    (∑ i : Fin 2, QuantumYield.quantumYield n35 i) = 1 ∧
    (∀ i : Fin 2, 0 ≤ QuantumYield.quantumYield n35 i ∧
      QuantumYield.quantumYield n35 i ≤ 1) ∧
    (∀ i : Fin 2, 0 < QuantumYield.quantumYield n35 i ↔ 0 < n35.rate i) :=
  QuantumYield.quantum_yield_theorem (N := n35)

end Witness

end

end ChemRelation
