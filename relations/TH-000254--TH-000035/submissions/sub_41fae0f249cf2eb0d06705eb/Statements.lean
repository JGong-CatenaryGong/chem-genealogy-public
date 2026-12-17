import Proofs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# 关系陈述层：主结果 `ChemRelation.Result` 与边界见证 / Relation statements: main result and witnesses

【中文】在声明的候选空间内认证的关系是**两通道/粗粒化产额模型层面的模型内等价**，而不是两套完整
理论的等价。左端 `AIEMORPH.phi` 以速率对 `(k_r, k_nr)` 定义发光产额；右端
`QuantumYield.quantumYield` 以并联一阶网络的通道速率定义量子产额。主结果 `ChemRelation.Result`
在显式对齐桥 BR3（`RateAlignment`）下证明：
1. 左端 `Φ` 逐环境等于右端指定辐射通道的量子产额；
2. 左端跨环境响应 `AIEMORPH.responseAt` 等于右端两个量子产额之差；
3. 左端判别式符号判据（`AIEMORPH.response_sign_criterion`）平移为右端量子产额之差的符号判据；
4. 右端守恒定理 `QuantumYield.quantum_yield_theorem` 在两通道实例上给出
   `Φ + k_nr/(k_r+k_nr) = 1`。

不计入结论：右端一般 `n` 通道守恒并不由左端推出；左端形态选择/跨环境符号判据也不由右端守恒
单独推出。两套完整理论不等价；桥前提失效或通道数超过“一个辐射通道 + 其余非辐射通道”的候选空间时，
两侧由具体边界见证区分（`ChemRelation.bridge_failure_distinguishable`、
`ChemRelation.finer_resolution`）。

[English] Inside the declared candidate space the certified relation is a **model-level equivalence on
the two-channel/coarse-grained yield model**, not an equivalence of the two full theories. The left
`AIEMORPH.phi` defines the emission yield by a rate pair `(k_r, k_nr)`; the right
`QuantumYield.quantumYield` defines quantum yields from the channel rates of a parallel first-order
network. Under the explicit alignment bridge BR3 (`RateAlignment`), the main result
`ChemRelation.Result` proves:
1. the left `Φ` equals the right designated radiative-channel quantum yield in each environment;
2. the left cross-environment response `AIEMORPH.responseAt` equals the difference of two right
   quantum yields;
3. the left discriminant sign criterion (`AIEMORPH.response_sign_criterion`) translates into a sign
   criterion for the difference of right quantum yields;
4. the right conservation theorem `QuantumYield.quantum_yield_theorem` on the two-channel instance
   gives `Φ + k_nr/(k_r+k_nr) = 1`.

Not claimed: the general `n`-channel right conservation is not derived from the left; the left
morphology-selection/cross-environment sign criterion is not derived from right conservation alone.
The two full theories are not equivalent; when the bridge fails or when the channel structure goes
beyond "one radiative channel plus the remaining nonradiative channels", the two sides are separated
by the concrete boundary witnesses (`ChemRelation.bridge_failure_distinguishable`,
`ChemRelation.finer_resolution`).
-/

namespace ChemRelation

/-- **主结果（模型内等价 / 产额对象同一与结果转移）。** 设 `Nref`、`Nagg` 是右端的两个有限并联
一阶网络，`rref`、`ragg` 分别是其指定辐射通道；设左端速率对 `(krRef, knrRef)`、`(krAgg, knrAgg)` 满足
`k_r>0`、`k_nr ≥ 0`，并通过桥前提 BR3 与右端网络对齐。则：
1. 左端发光产额等右端指定通道产额；
2. 左端跨环境响应等右端两产额之差；
3. 左端判别式的符号判据等右端产额之差的符号判据；
4. 右端守恒定理在两通道实例上给出左端产额的互补恒等式。

This theorem does not assert equivalence of the two full theories; see the boundary witnesses below.

**Main result (model-level equivalence / shared yield object and result transfer).** Let `Nref` and
`Nagg` be two finite parallel first-order right networks with designated radiative channels `rref`
and `ragg`; let the left rate pairs `(krRef, knrRef)` and `(krAgg, knrAgg)` satisfy `k_r>0` and
`k_nr ≥ 0` and be aligned with the right networks by bridge premise BR3. Then:
1. the left emission yield equals the right designated-channel yield;
2. the left cross-environment response equals the difference of the two right yields;
3. the left discriminant sign criterion equals the sign criterion for the difference of the right
   yields;
4. the right conservation theorem on the two-channel instance gives the left yield-complement
   identity.

This theorem does not assert equivalence of the two full theories; see the boundary witnesses below. -/
theorem Result
    {ι_ref ι_agg : Type*} [Fintype ι_ref] [Fintype ι_agg]
    (Nref : QuantumYield.ParallelDecayNetwork ι_ref)
    (Nagg : QuantumYield.ParallelDecayNetwork ι_agg)
    (rref : ι_ref) (ragg : ι_agg)
    (krRef knrRef krAgg knrAgg : ℝ)
    (hkrRef : 0 < krRef) (hknrRef : 0 ≤ knrRef)
    (hkrAgg : 0 < krAgg) (hknrAgg : 0 ≤ knrAgg)
    (hRef : RateAlignment krRef knrRef Nref rref)
    (hAgg : RateAlignment krAgg knrAgg Nagg ragg) :
    AIEMORPH.phi krRef knrRef = QuantumYield.quantumYield Nref rref ∧
    AIEMORPH.phi krAgg knrAgg = QuantumYield.quantumYield Nagg ragg ∧
    AIEMORPH.responseAt (pairRates krRef krAgg) (pairRates knrRef knrAgg) (0 : Fin 1) =
      QuantumYield.quantumYield Nagg ragg - QuantumYield.quantumYield Nref rref ∧
    (0 < QuantumYield.quantumYield Nagg ragg - QuantumYield.quantumYield Nref rref ↔
       krAgg * knrRef > krRef * knrAgg) ∧
    (QuantumYield.quantumYield Nagg ragg - QuantumYield.quantumYield Nref rref = 0 ↔
       krAgg * knrRef = krRef * knrAgg) ∧
    (QuantumYield.quantumYield Nagg ragg - QuantumYield.quantumYield Nref rref < 0 ↔
       krAgg * knrRef < krRef * knrAgg) ∧
    (AIEMORPH.phi krRef knrRef + knrRef / (krRef + knrRef) = 1) ∧
    (AIEMORPH.phi krAgg knrAgg + knrAgg / (krAgg + knrAgg) = 1) := by
  have hphiRef : AIEMORPH.phi krRef knrRef = QuantumYield.quantumYield Nref rref :=
    phi_of_alignment Nref rref hRef
  have hphiAgg : AIEMORPH.phi krAgg knrAgg = QuantumYield.quantumYield Nagg ragg :=
    phi_of_alignment Nagg ragg hAgg
  have hresp :
      AIEMORPH.responseAt (pairRates krRef krAgg) (pairRates knrRef knrAgg) (0 : Fin 1) =
        QuantumYield.quantumYield Nagg ragg - QuantumYield.quantumYield Nref rref := by
    simp [AIEMORPH.responseAt, AIEMORPH.delta, pairRates, hphiAgg, hphiRef]
  have hpairKr : ∀ (m : Fin 1) (s : AIEMORPH.Env), 0 < pairRates krRef krAgg m s := by
    intro m s
    cases s <;> simp [pairRates, hkrRef, hkrAgg]
  have hpairKnr : ∀ (m : Fin 1) (s : AIEMORPH.Env), 0 ≤ pairRates knrRef knrAgg m s := by
    intro m s
    cases s <;> simp [pairRates, hknrRef, hknrAgg]
  have hsign := AIEMORPH.response_sign_criterion
    (pairRates krRef krAgg) (pairRates knrRef knrAgg) hpairKr hpairKnr (0 : Fin 1)
  rw [hresp] at hsign
  simp only [pairRates] at hsign
  exact ⟨hphiRef, hphiAgg, hresp, hsign.1, hsign.2.1, hsign.2.2,
    yield_complement krRef knrRef hkrRef hknrRef,
    yield_complement krAgg knrAgg hkrAgg hknrAgg⟩

/-- 判别式版本的符号判据转移：左端 `AIEMORPH.discriminant` 的符号与右端量子产额之差的符号一致。
    
    Discriminant-form sign transfer: the sign of the left `AIEMORPH.discriminant` agrees with the
    sign of the difference of the right quantum yields. -/
theorem discriminant_transfer
    {ι_ref ι_agg : Type*} [Fintype ι_ref] [Fintype ι_agg]
    (Nref : QuantumYield.ParallelDecayNetwork ι_ref)
    (Nagg : QuantumYield.ParallelDecayNetwork ι_agg)
    (rref : ι_ref) (ragg : ι_agg)
    (krRef knrRef krAgg knrAgg : ℝ)
    (hkrRef : 0 < krRef) (hknrRef : 0 ≤ knrRef)
    (hkrAgg : 0 < krAgg) (hknrAgg : 0 ≤ knrAgg)
    (hRef : RateAlignment krRef knrRef Nref rref)
    (hAgg : RateAlignment krAgg knrAgg Nagg ragg) :
    (0 < QuantumYield.quantumYield Nagg ragg - QuantumYield.quantumYield Nref rref ↔
       0 < AIEMORPH.discriminant krAgg knrAgg krRef knrRef) ∧
    (QuantumYield.quantumYield Nagg ragg - QuantumYield.quantumYield Nref rref = 0 ↔
       AIEMORPH.discriminant krAgg knrAgg krRef knrRef = 0) ∧
    (QuantumYield.quantumYield Nagg ragg - QuantumYield.quantumYield Nref rref < 0 ↔
       AIEMORPH.discriminant krAgg knrAgg krRef knrRef < 0) := by
  have h := Result Nref Nagg rref ragg krRef knrRef krAgg knrAgg
    hkrRef hknrRef hkrAgg hknrAgg hRef hAgg
  have hpairKr : ∀ (m : Fin 1) (s : AIEMORPH.Env), 0 < pairRates krRef krAgg m s := by
    intro m s
    cases s <;> simp [pairRates, hkrRef, hkrAgg]
  have hpairKnr : ∀ (m : Fin 1) (s : AIEMORPH.Env), 0 ≤ pairRates knrRef knrAgg m s := by
    intro m s
    cases s <;> simp [pairRates, hknrRef, hknrAgg]
  have hdisc := AIEMORPH.discriminant_sign_criterion
    (pairRates krRef krAgg) (pairRates knrRef knrAgg) hpairKr hpairKnr (0 : Fin 1)
  rw [h.2.2.1] at hdisc
  simpa [AIEMORPH.discriminantAt, pairRates] using hdisc

/-! ### Concrete non-vacuity witnesses -/

/-- 见证用参考网络：速率 `(1, 2)`，指定辐射通道 `0`。
    
    Reference witness network: rates `(1, 2)` with designated radiative channel `0`. -/
noncomputable def witnessNRef : QuantumYield.ParallelDecayNetwork (Fin 2) :=
  twoChannelNetwork 1 2 (by norm_num) (by norm_num)

/-- 见证用聚集网络：速率 `(2, 1)`，指定辐射通道 `0`。
    
    Aggregate witness network: rates `(2, 1)` with designated radiative channel `0`. -/
noncomputable def witnessNAgg : QuantumYield.ParallelDecayNetwork (Fin 2) :=
  twoChannelNetwork 2 1 (by norm_num) (by norm_num)

theorem witnessNRef_rate_zero : witnessNRef.rate 0 = 1 := by
  simp [witnessNRef, twoChannelNetwork]

theorem witnessNRef_totalRate : QuantumYield.totalRate witnessNRef = 3 := by
  simp [witnessNRef, twoChannelNetwork, QuantumYield.totalRate, Fin.sum_univ_two]
  norm_num

theorem witnessNAgg_rate_zero : witnessNAgg.rate 0 = 2 := by
  simp [witnessNAgg, twoChannelNetwork]

theorem witnessNAgg_totalRate : QuantumYield.totalRate witnessNAgg = 3 := by
  simp [witnessNAgg, twoChannelNetwork, QuantumYield.totalRate, Fin.sum_univ_two]
  norm_num

theorem witness_ref_alignment : RateAlignment 1 2 witnessNRef 0 := by
  constructor
  · simpa using witnessNRef_rate_zero.symm
  · unfold nonradiativeTotal
    rw [witnessNRef_totalRate, witnessNRef_rate_zero]
    norm_num

theorem witness_agg_alignment : RateAlignment 2 1 witnessNAgg 0 := by
  constructor
  · simpa using witnessNAgg_rate_zero.symm
  · unfold nonradiativeTotal
    rw [witnessNAgg_totalRate, witnessNAgg_rate_zero]
    norm_num

/-- 非空具体见证：`ChemRelation.Result` 在 `(krRef,knrRef)=(1,2)`、
`(krAgg,knrAgg)=(2,1)` 上的实例。它给出 `Δ = 1/3 > 0`、右端产额差 `= 1/3`，并满足互补恒等式。
    
    Nonempty concrete witness: `ChemRelation.Result` at `(krRef,knrRef)=(1,2)` and
    `(krAgg,knrAgg)=(2,1)`. It gives `Δ = 1/3 > 0`, the right yield difference `= 1/3`, and the
    complement identities. -/
theorem witness_Result :
    AIEMORPH.delta 2 1 1 2 = (1 : ℝ) / 3 ∧
    QuantumYield.quantumYield witnessNAgg 0 = (2 : ℝ) / 3 ∧
    QuantumYield.quantumYield witnessNRef 0 = (1 : ℝ) / 3 ∧
    AIEMORPH.delta 2 1 1 2 =
      QuantumYield.quantumYield witnessNAgg 0 - QuantumYield.quantumYield witnessNRef 0 ∧
    0 < QuantumYield.quantumYield witnessNAgg 0 - QuantumYield.quantumYield witnessNRef 0 := by
  have h := Result (Nref := witnessNRef) (Nagg := witnessNAgg) (rref := 0) (ragg := 0)
    (krRef := 1) (knrRef := 2) (krAgg := 2) (knrAgg := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    witness_ref_alignment witness_agg_alignment
  have hdelta : AIEMORPH.delta 2 1 1 2 =
      QuantumYield.quantumYield witnessNAgg 0 - QuantumYield.quantumYield witnessNRef 0 := by
    simpa [AIEMORPH.responseAt, AIEMORPH.delta, pairRates] using h.2.2.1
  have hqref : QuantumYield.quantumYield witnessNRef 0 = (1 : ℝ) / 3 := by
    rw [show witnessNRef = twoChannelNetwork 1 2 (by norm_num) (by norm_num) from rfl]
    rw [twoChannelNetwork_yield_zero]
    norm_num
  have hqagg : QuantumYield.quantumYield witnessNAgg 0 = (2 : ℝ) / 3 := by
    rw [show witnessNAgg = twoChannelNetwork 2 1 (by norm_num) (by norm_num) from rfl]
    rw [twoChannelNetwork_yield_zero]
    norm_num
  refine ⟨?_, hqagg, hqref, hdelta, ?_⟩
  · rw [hdelta, hqagg, hqref]
    norm_num
  · rw [hqagg, hqref]
    norm_num

/-! ### Boundary and exclusion witnesses -/

/-- 见证用“错误对齐”网络：速率 `(1, 3)`，指定通道 `0`。
    
    Witness network for a failed alignment: rates `(1, 3)` with designated channel `0`. -/
noncomputable def witnessN13 : QuantumYield.ParallelDecayNetwork (Fin 2) :=
  twoChannelNetwork 1 3 (by norm_num) (by norm_num)

/-- 桥前提失效的具体见证：左端速率对 `(1,1)` 与右端网络 `(1,3)` 的指定通道不对齐（后者总剩余
通道速率为 `3`，不是 `1`），而且两侧产额 `1/2` 与 `1/4` 不同。因此当 BR3 不成立时，两侧可区分。
    
    Concrete witness for bridge failure: the left rate pair `(1,1)` is not aligned with the
    designated channel of the right network `(1,3)` (the remaining channel rate is `3`, not `1`),
    and the two yields `1/2` and `1/4` differ. Hence the two sides are distinguishable when BR3
    fails. -/
theorem bridge_failure_distinguishable :
    ¬ RateAlignment 1 1 witnessN13 0 ∧
    AIEMORPH.phi 1 1 ≠ QuantumYield.quantumYield witnessN13 0 := by
  constructor
  · intro h
    have h2 := h.2
    have hrate : witnessN13.rate 0 = 1 := by simp [witnessN13, twoChannelNetwork]
    have htot : QuantumYield.totalRate witnessN13 = 4 := by
      simp [witnessN13, twoChannelNetwork, QuantumYield.totalRate, Fin.sum_univ_two]
      norm_num
    unfold nonradiativeTotal at h2
    rw [htot, hrate] at h2
    norm_num at h2
  · have hq : QuantumYield.quantumYield witnessN13 0 = (1 : ℝ) / 4 := by
      rw [show witnessN13 = twoChannelNetwork 1 3 (by norm_num) (by norm_num) from rfl]
      rw [twoChannelNetwork_yield_zero]
      norm_num
    rw [hq]
    norm_num [AIEMORPH.phi]

/-- 细分见证：三通道网络 `(1,2,3)` 的两个非辐射通道产额分别为 `1/3` 与 `1/2`（可区分），但左端
把它们并入总非辐射速率 `5` 后只看到辐射产额 `1/6`。这说明左端模型是右端网络的粗粒化，右端保留了
更细的通道信息，两者不是完整的模型等价。
    
    Refinement witness: in the three-channel network `(1,2,3)` the two nonradiative channels have
    distinct yields `1/3` and `1/2`, whereas the left coarse-graining with total nonradiative rate
    `5` sees only the radiative yield `1/6`. Thus the left model is a coarse-graining of the right
    network and the right keeps finer channel information; the two are not equivalent as full
    models. -/
noncomputable def threeChannelNetwork : QuantumYield.ParallelDecayNetwork (Fin 3) where
  rate := fun i => (i.val : ℝ) + 1
  rate_nonneg := by
    intro i
    positivity
  total_pos := by
    have h : (∑ i : Fin 3, ((i.val : ℝ) + 1)) = 6 := by
      rw [Fin.sum_univ_three]
      norm_num
    rw [h]
    norm_num

theorem finer_resolution :
    QuantumYield.quantumYield threeChannelNetwork 1 = (1 : ℝ) / 3 ∧
    QuantumYield.quantumYield threeChannelNetwork 2 = (1 : ℝ) / 2 ∧
    QuantumYield.quantumYield threeChannelNetwork 1 ≠
      QuantumYield.quantumYield threeChannelNetwork 2 ∧
    AIEMORPH.phi (threeChannelNetwork.rate 0)
      (nonradiativeTotal threeChannelNetwork 0) = (1 : ℝ) / 6 := by
  have htot : QuantumYield.totalRate threeChannelNetwork = 6 := by
    simp [threeChannelNetwork, QuantumYield.totalRate, Fin.sum_univ_three]
    norm_num
  have hr0 : threeChannelNetwork.rate 0 = 1 := by norm_num [threeChannelNetwork]
  have hr1 : threeChannelNetwork.rate 1 = 2 := by norm_num [threeChannelNetwork]
  have hr2 : threeChannelNetwork.rate 2 = 3 := by norm_num [threeChannelNetwork]
  have hq1 : QuantumYield.quantumYield threeChannelNetwork 1 = (1 : ℝ) / 3 := by
    unfold QuantumYield.quantumYield
    rw [hr1, htot]
    norm_num
  have hq2 : QuantumYield.quantumYield threeChannelNetwork 2 = (1 : ℝ) / 2 := by
    unfold QuantumYield.quantumYield
    rw [hr2, htot]
    norm_num
  have hq0 : QuantumYield.quantumYield threeChannelNetwork 0 = (1 : ℝ) / 6 := by
    unfold QuantumYield.quantumYield
    rw [hr0, htot]
  refine ⟨hq1, hq2, ?_, ?_⟩
  · rw [hq1, hq2]
    norm_num
  · rw [phi_coarseGrain]
    exact hq0

/-- 零辐射通道边界：右端守恒仍然成立（通道速率为 `0` 与 `1`），但左端符号判据的假设 `k_r>0`
在该通道上不成立。因此右端守恒的适用域严格宽于左端符号判据的适用域；桥 BR3 把两者连接时，
`k_r>0` 是左端先验假设而不是由右端守恒推出的结论。
    
    Zero-radiative-channel boundary: the right conservation still holds (channel rates `0` and
    `1`), while the left sign criterion's hypothesis `k_r>0` fails at that channel. Hence the domain
    of the right conservation is strictly wider than that of the left sign criterion; when bridge
    BR3 connects them, `k_r>0` is a left-side prior assumption and not a consequence of right
    conservation. -/
noncomputable def zeroRadiativeNetwork : QuantumYield.ParallelDecayNetwork (Fin 2) where
  rate := fun i => if i = 0 then 0 else 1
  rate_nonneg := by
    intro i
    by_cases h : i = 0 <;> simp [h]
  total_pos := by
    have h : (∑ i : Fin 2, (if i = 0 then (0 : ℝ) else 1)) = 1 := by
      rw [Fin.sum_univ_two]
      norm_num
    rw [h]
    norm_num

theorem zero_radiative_conservation :
    (∑ i : Fin 2, QuantumYield.quantumYield zeroRadiativeNetwork i) = 1 ∧
    QuantumYield.quantumYield zeroRadiativeNetwork 0 = 0 := by
  constructor
  · exact QuantumYield.sum_quantumYield_eq_one zeroRadiativeNetwork
  · unfold QuantumYield.quantumYield
    have hrate : zeroRadiativeNetwork.rate 0 = 0 := by simp [zeroRadiativeNetwork]
    have htot : QuantumYield.totalRate zeroRadiativeNetwork = 1 := by
      simp [zeroRadiativeNetwork, QuantumYield.totalRate, Fin.sum_univ_two]
    rw [hrate, htot]
    norm_num

end ChemRelation
