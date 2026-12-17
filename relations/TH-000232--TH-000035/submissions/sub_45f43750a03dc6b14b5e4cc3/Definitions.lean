/-
  ChemLean relation — TH-000232 (Photon-Counting Quantum Yield of a Single
  Prompt Emitting State) vs TH-000035 (Quantum Yield).

  Bridge layer / 桥接层.

  [English] The left theory models one prompt emitting state with population
  `N(t)`, a radiative decay channel of rate `kr > 0` and a total nonradiative
  decay channel of rate `knr ≥ 0`; its quantum yield is defined by the complete
  time-integrated radiative photon count, `Φ = Nγ / N0`.  The right theory
  models a finite family of parallel first-order decay channels with rates
  `k_i ≥ 0` and total rate `Σ_i k_i > 0`, and defines `Φ_i = k_i / Σ_j k_j`.
  The bridge decodes the left pair `(kr, knr)` as the two-channel right network
  with rates `(k₀, k₁) = (kr, knr)`: channel `0` is the radiative channel and
  channel `1` is the lumped nonradiative channel.  The general lumping form
  replaces `knr` by the sum of all right-hand channels other than a
  distinguished channel `i`, which is the meaning of the left card's "total
  nonradiative rate".  The bridge premises are stated as the `Prop`s
  `ChemRelation.bridgePremise` and `ChemRelation.bridgePremiseLumping` and are
  proved here, not assumed.

  [中文] 左工件建模单一瞬时发光态：布居为 `N(t)`，有辐射通道（速率
  `kr > 0`）与总非辐射通道（速率 `knr ≥ 0`），其量子产率由全时积分辐射光子数
  定义，`Φ = Nγ / N0`。右工件建模有限个并联一级衰变通道，速率 `k_i ≥ 0`、
  总速率 `Σ_i k_i > 0`，并定义 `Φ_i = k_i / Σ_j k_j`。桥把左工件的
  `(kr, knr)` 解码为右工件的两通道网络，速率 `(k₀, k₁) = (kr, knr)`：通道 `0`
  是辐射通道，通道 `1` 是合并的非辐射通道。一般合并形式用除指定通道 `i` 之外
  所有右通道速率之和替代 `knr`，这正是左卡片“总非辐射速率”的含义。桥前提写成
  `Prop` 形式的 `ChemRelation.bridgePremise` 与
  `ChemRelation.bridgePremiseLumping`，并在此证明而非假设。

  Units convention (BP3): both interfaces work with bare real rates in one
  coherent first-order rate unit (e.g. s$^{-1}$), with dimensionless yields;
  no numerical conversion is performed by the bridge.  Both sides' cards fix no
  temperature, pressure or standard state.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-! ## Symbol mapping: the two-channel decoding -/

/-- **Two-channel decoding (BP1).**  The left pair `(kr, knr)` is written as the
`Fin 2` right-hand network with channel rates `k₀ = kr` (radiative) and
`k₁ = knr` (total nonradiative).  This is a definitional dictionary, not a
physical premise: the left's admissible hypotheses `0 < kr`, `0 ≤ knr` supply
the right-hand fields `rate_nonneg` and `total_pos` (BP2, proved below).

  **两通道解码（BP1）。** 把左工件的 `(kr, knr)` 写成 `Fin 2` 右工件网络，通道
  速率 `k₀ = kr`（辐射）与 `k₁ = knr`（总非辐射）。这是定义性字典而非物理前提：
  左工件的可容许假设 `0 < kr`、`0 ≤ knr` 提供右工件的字段 `rate_nonneg` 与
  `total_pos`（BP2，在下方证明）。 -/
def twoChannelNetwork (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    QuantumYield.ParallelDecayNetwork (Fin 2) where
  rate := fun i : Fin 2 => if i = 0 then kr else knr
  rate_nonneg := by
    intro i
    fin_cases i <;> simp [hkr.le, hknr]
  total_pos := by
    have hsum : (∑ i : Fin 2, (fun i : Fin 2 => if i = 0 then kr else knr) i)
        = kr + knr := by
      simp [Fin.sum_univ_two]
    rw [hsum]
    linarith

/-- Channel `0` rate is the radiative rate `kr`. -/
@[simp] theorem twoChannelNetwork_rate_zero (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    (twoChannelNetwork kr knr hkr hknr).rate 0 = kr := by
  simp [twoChannelNetwork]

/-- Channel `1` rate is the total nonradiative rate `knr`. -/
@[simp] theorem twoChannelNetwork_rate_one (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    (twoChannelNetwork kr knr hkr hknr).rate 1 = knr := by
  simp [twoChannelNetwork]

/-- The right-hand total rate of the decoded network is `kr + knr`, matching
the left-hand `PHOTONQY.totalRate`. -/
theorem twoChannelNetwork_totalRate (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    QuantumYield.totalRate (twoChannelNetwork kr knr hkr hknr) = kr + knr := by
  simp [QuantumYield.totalRate, twoChannelNetwork, Fin.sum_univ_two]

/-- The right-hand yield of the radiative channel is the radiative branching
fraction `kr / (kr + knr)`. -/
theorem twoChannelNetwork_yield_zero (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0
      = kr / (kr + knr) := by
  simp [QuantumYield.quantumYield, twoChannelNetwork_totalRate]

/-- The right-hand yield of the lumped nonradiative channel is
`knr / (kr + knr)`. -/
theorem twoChannelNetwork_yield_one (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 1
      = knr / (kr + knr) := by
  simp [QuantumYield.quantumYield, twoChannelNetwork_totalRate]

/-- **Lumped nonradiative rate (general decoding).**  For a right-hand network
`N` and a distinguished channel `i`, the sum of the rates of all other channels
is the left card's "total nonradiative rate" when channel `i` is the radiative
channel.  This is the dictionary used by the general lumping bridge.

  **合并的非辐射速率（一般解码）。** 对右工件网络 `N` 与指定通道 `i`，其余所有通道
  速率之和就是左卡片在通道 `i` 为辐射通道时的“总非辐射速率”。这是一般合并桥所用
  的字典。 -/
def nonradiativeRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, N.rate j

/-! ## Bridge premises -/

/-- **Bridge premise `bridgePremise` (BP5).**  The left photon-counting quantum
yield equals the right yield of the decoded radiative channel.  This is the
quantity identification that the right card's definition gap leaves open: the
right card defines `Φ_i` only as a rate ratio, while the left card supplies the
first-order population and photon-count model.  The premise is discharged by
`ChemRelation.bridgePremise_holds`, not left as an assumption.

  **桥前提 `bridgePremise`（BP5）。** 左工件的光子计数量子产率等于解码后右工件的
  辐射通道产率。这正是右卡片定义缺口所开放的量识别：右卡片只把 `Φ_i` 定义为速率比，
  而左卡片提供了所需的一级布居与光子计数模型。该前提由
  `ChemRelation.bridgePremise_holds` 证明消解，不作为假设保留。 -/
def bridgePremise (N0 kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) : Prop :=
  PHOTONQY.quantumYield N0 kr knr
    = QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0

/-- The two-channel quantity-identification bridge is proved, not assumed.
It combines the left integral theorem `PHOTONQY.quantumYield_eq_rateRatio` with
the right definition of `QuantumYield.quantumYield` at the decoded channel.

  **两通道量识别桥是可证明的，不作为假设。** 它把左积分定理
  `PHOTONQY.quantumYield_eq_rateRatio` 与右定义 `QuantumYield.quantumYield`
  在解码通道处的取值结合起来。 -/
theorem bridgePremise_holds {N0 kr knr : ℝ} (hN0 : 0 < N0) (hkr : 0 < kr)
    (hknr : 0 ≤ knr) : bridgePremise N0 kr knr hkr hknr := by
  rw [bridgePremise, PHOTONQY.quantumYield_eq_rateRatio hN0 hkr hknr,
    twoChannelNetwork_yield_zero]

/-- **Bridge premise `bridgePremiseLumping` (BP6).**  General form of BP5: for
any finite right-hand network and any distinguished open channel `i`, the left
photon-counting yield with radiative rate `k_i` and nonradiative rate equal to
all other channel rates equals the right yield of channel `i`.  This is the
strict form of the left card's "total nonradiative rate" semantics and is
proved by `ChemRelation.lumping_yield`.

  **桥前提 `bridgePremiseLumping`（BP6）。** BP5 的一般形式：对任意有限右工件网络与
  任意指定的开放通道 `i`，以辐射速率 `k_i`、非辐射速率为其余通道速率之和代入左工件
  光子计数量子产率，得到右工件通道 `i` 的产率。这是左卡片“总非辐射速率”语义的严格
  形式，由 `ChemRelation.lumping_yield` 证明。 -/
def bridgePremiseLumping {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (i : ι) (N0 : ℝ) : Prop :=
  PHOTONQY.quantumYield N0 (N.rate i) (nonradiativeRate N i)
    = QuantumYield.quantumYield N i

/-! ## Reference normalization (BP4) -/

/-- **Reference-normalization independence (BP4).**  The left yield is defined as
`Nγ / N0` for `N0 > 0`, while the right yield is a rate ratio with no reference
population.  The identification is legitimate because the left yield is
independent of `N0`: both values equal `kr / (kr + knr)`.

  **参考归一化无关性（BP4）。** 左产率定义为 `Nγ / N0`（`N0 > 0`），而右产率是
  不含参考布居的速率比。由于左产率不依赖 `N0`（两者都等于 `kr / (kr + knr)`），
  该识别是合法的。 -/
theorem quantumYield_independent_of_N0 {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 ≤ knr)
    {N0 N0' : ℝ} (hN0 : 0 < N0) (hN0' : 0 < N0') :
    PHOTONQY.quantumYield N0 kr knr = PHOTONQY.quantumYield N0' kr knr := by
  rw [PHOTONQY.quantumYield_eq_rateRatio hN0 hkr hknr,
    PHOTONQY.quantumYield_eq_rateRatio hN0' hkr hknr]

end

end ChemRelation
