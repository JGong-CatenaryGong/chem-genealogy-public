import Definitions

/-!
# 关系桥引理 / Bridge lemmas for the relation

【中文】本模块证明左端 `AIEMORPH` 的发光产额/响应与右端 `QuantumYield` 的并联一阶网络产额之间
的桥引理：
1. 两通道嵌入：左端速率对 `(kr, knr)` 对应右端两通道网络的通道 `0`，`Φ` 逐点相同；
2. 守恒转移：右端 `QuantumYield.quantum_yield_theorem` 在两通道实例上给出
   `Φ + knr/(kr+knr) = 1`；
3. 粗粒化：右端任一网络指定通道 `r` 的产额等于左端把其余通道速率之和作为 `knr` 时的 `Φ`；
4. 对齐桥：`RateAlignment` 由任意左端速率对构造出的两通道网络可满足（非空虚）。

[English] This module proves the bridge lemmas between the left `AIEMORPH` emission yield/response
and the right `QuantumYield` parallel first-order-network yields:
1. two-channel embedding: a left rate pair `(kr, knr)` maps to channel `0` of a right two-channel
   network, with pointwise-equal `Φ`;
2. conservation transfer: the right `QuantumYield.quantum_yield_theorem` on the two-channel
   instance gives `Φ + knr/(kr+knr) = 1`;
3. coarse-graining: the yield of a designated channel `r` of any right network equals the left
   `Φ` with `knr` set to the sum of the remaining channel rates;
4. alignment bridge: `RateAlignment` is satisfiable by the two-channel network built from any left
   rate pair (non-vacuity).
-/

namespace ChemRelation

/-! ### Two-channel network helpers -/

theorem twoChannelNetwork_rate_zero {kr knr : ℝ} {hkr : 0 < kr} {hknr : 0 ≤ knr} :
    (twoChannelNetwork kr knr hkr hknr).rate 0 = kr := by
  simp [twoChannelNetwork]

theorem twoChannelNetwork_rate_one {kr knr : ℝ} {hkr : 0 < kr} {hknr : 0 ≤ knr} :
    (twoChannelNetwork kr knr hkr hknr).rate 1 = knr := by
  simp [twoChannelNetwork]

theorem twoChannelNetwork_totalRate {kr knr : ℝ} {hkr : 0 < kr} {hknr : 0 ≤ knr} :
    QuantumYield.totalRate (twoChannelNetwork kr knr hkr hknr) = kr + knr := by
  unfold QuantumYield.totalRate
  rw [Fin.sum_univ_two]
  simp [twoChannelNetwork]

theorem twoChannelNetwork_yield_zero {kr knr : ℝ} {hkr : 0 < kr} {hknr : 0 ≤ knr} :
    QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0 = kr / (kr + knr) := by
  unfold QuantumYield.quantumYield
  rw [twoChannelNetwork_rate_zero, twoChannelNetwork_totalRate]

theorem twoChannelNetwork_yield_one {kr knr : ℝ} {hkr : 0 < kr} {hknr : 0 ≤ knr} :
    QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 1 = knr / (kr + knr) := by
  unfold QuantumYield.quantumYield
  rw [twoChannelNetwork_rate_one, twoChannelNetwork_totalRate]

/-- 左端发光产额等于两通道右端网络通道 `0` 的量子产额。
    
    The left emission yield equals channel `0`'s quantum yield of the two-channel right network. -/
theorem phi_twoChannel_zero {kr knr : ℝ} {hkr : 0 < kr} {hknr : 0 ≤ knr} :
    AIEMORPH.phi kr knr = QuantumYield.quantumYield (twoChannelNetwork kr knr hkr hknr) 0 := by
  rw [twoChannelNetwork_yield_zero]
  rfl

/-- 右端守恒定理在两通道实例上的转移：左端两通道产额互补为 `1`。
    
    Transfer of the right conservation theorem to the two-channel instance: the two left
    two-channel yields sum strictly to `1`. -/
theorem yield_complement (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    AIEMORPH.phi kr knr + knr / (kr + knr) = 1 := by
  let N := twoChannelNetwork kr knr hkr hknr
  have hcons : (∑ i : Fin 2, QuantumYield.quantumYield N i) = 1 :=
    (QuantumYield.quantum_yield_theorem N).1
  rw [Fin.sum_univ_two] at hcons
  have h0 : QuantumYield.quantumYield N 0 = AIEMORPH.phi kr knr :=
    (phi_twoChannel_zero (kr := kr) (knr := knr) (hkr := hkr) (hknr := hknr)).symm
  have h1 : QuantumYield.quantumYield N 1 = knr / (kr + knr) := by
    simpa [N] using (twoChannelNetwork_yield_one (kr := kr) (knr := knr) (hkr := hkr) (hknr := hknr))
  rw [h0, h1] at hcons
  exact hcons

/-! ### Coarse-graining of a right network -/

/-- 右端网络除指定通道外的总速率非负（由右端 `rate_le_totalRate` 推出）。
    
    The right-network total rate outside a designated channel is nonnegative (derived from the
    right `rate_le_totalRate`). -/
theorem nonradiativeTotal_nonneg {ι : Type*} [Fintype ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (r : ι) :
    0 ≤ nonradiativeTotal N r := by
  unfold nonradiativeTotal
  have h := QuantumYield.rate_le_totalRate N r
  linarith

/-- 指定通道速率与其余通道总速率之和等于网络总速率。
    
    The designated channel rate plus the total rate of the remaining channels equals the network
    total rate. -/
theorem rate_add_nonradiativeTotal {ι : Type*} [Fintype ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (r : ι) :
    N.rate r + nonradiativeTotal N r = QuantumYield.totalRate N := by
  unfold nonradiativeTotal
  ring

/-- 粗粒化恒等式：右端网络中指定通道 `r` 的量子产额等于左端把其余通道总速率作为 `knr` 时的
    发光产额。
    
    Coarse-graining identity: the quantum yield of the designated channel `r` in a right network
    equals the left emission yield when the total rate of the remaining channels is taken as `knr`. -/
theorem phi_coarseGrain {ι : Type*} [Fintype ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (r : ι) :
    AIEMORPH.phi (N.rate r) (nonradiativeTotal N r) = QuantumYield.quantumYield N r := by
  unfold AIEMORPH.phi QuantumYield.quantumYield
  rw [rate_add_nonradiativeTotal]

/-- 对齐后左端产额等于右端指定通道产额。
    
    Under alignment, the left yield equals the right designated-channel yield. -/
theorem phi_of_alignment {ι : Type*} [Fintype ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (r : ι) {kr knr : ℝ}
    (h : RateAlignment kr knr N r) :
    AIEMORPH.phi kr knr = QuantumYield.quantumYield N r := by
  rcases h with ⟨hkr, hknr⟩
  rw [hkr, hknr]
  exact phi_coarseGrain N r

/-! ### Non-vacuity of the alignment bridge -/

/-- 任意右端网络与其指定通道给出一个满足对齐桥的左端速率对。
    
    Any right network with a designated channel yields a left rate pair satisfying the alignment
    bridge. -/
theorem rateAlignment_self {ι : Type*} [Fintype ι]
    (N : QuantumYield.ParallelDecayNetwork ι) (r : ι) :
    RateAlignment (N.rate r) (nonradiativeTotal N r) N r :=
  ⟨rfl, rfl⟩

/-- 任意左端速率对都可由所构造的两通道右端网络实现对齐桥（桥前提非空虚）。
    
    Every left rate pair is realized by the constructed two-channel right network so that the
    alignment bridge holds (the bridge premise is non-vacuous). -/
theorem rateAlignment_twoChannel (kr knr : ℝ) (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    RateAlignment kr knr (twoChannelNetwork kr knr hkr hknr) 0 := by
  constructor
  · exact (twoChannelNetwork_rate_zero (kr := kr) (knr := knr) (hkr := hkr) (hknr := hknr)).symm
  · unfold nonradiativeTotal
    rw [twoChannelNetwork_totalRate, twoChannelNetwork_rate_zero]
    ring

end ChemRelation
