import Proofs

/-!
# 关系陈述层：主结果 `ChemRelation.Result` / Relation statement layer: main result

【中文】在候选空间内，本工件认证的关系是**聚合 → 量子产额比较片段的条件性结果等价**：
* 无条件部分：两侧使用完全相同的双通道量子产额映射 `Φ = k_r/(k_r+k_nr)`，并且都证明同一个单调性结果
  “非辐射速率下降 ⇒ Φ 上升”（`ChemRelation.yieldCore_resultEquivalence`）；
* 条件部分：在显式桥前提 BR2 下，即两个物态上的速率满足
  $A_{nr}\exp(-B_e/(k_BT))=\gamma|V|^2W_e$（共同 $\gamma>0$、$V\ne0$），左端的可达势垒判据
  $B_{\mathrm{sol}}<B_{\mathrm{agg}}$ 与右端的 Franck–Condon 密度判据
  $W_{\mathrm{agg}}<W_{\mathrm{sol}}$ 互相等价，且两侧给出同一个 $\Phi$ 比较
  （`ChemRelation.Result`）。桥前提是显式假设，不是任一理论卡的定理；若把 $W$ 固定在两个物态上，
  桥前提不可能成立（`ChemRelation.fixedW_bridge_fails`），因此两套速率律在驱动变量上可区分。

[English] Inside the declared candidate space, the certified relation is a **conditional result
equivalence for the aggregation-to-quantum-yield comparison fragment**:
* unconditional part: both sides use exactly the same two-channel quantum-yield map
  `Φ = k_r/(k_r+k_nr)` and both prove the same monotonicity result "decreasing nonradiative rate implies
  increasing Φ" (`ChemRelation.yieldCore_resultEquivalence`);
* conditional part: under the explicit bridge premise BR2, i.e. the rates of the two states satisfy
  $A_{nr}\exp(-B_e/(k_BT))=\gamma|V|^2W_e$ with common $\gamma>0$ and $V\ne0$, the left access-barrier
  criterion $B_{\mathrm{sol}}<B_{\mathrm{agg}}$ and the right Franck–Condon-density criterion
  $W_{\mathrm{agg}}<W_{\mathrm{sol}}$ are equivalent and both sides give the same $\Phi$ comparison
  (`ChemRelation.Result`). The bridge is an explicit hypothesis, not a theorem of either card; if `W` is
  held fixed across the two states, the bridge cannot hold (`ChemRelation.fixedW_bridge_fails`), so the
  two rate laws are distinguishable in their driving variables.
-/

namespace ChemRelation

/--
【中文】**主结果（条件性结果等价）。** 设左端共享参数组 `M`（以结构字段携带 $k_r>0$、$A_{nr}>0$、
$T>0$、$k_B>0$）、右端常数前因子 $\gamma>0$ 与非零耦合 $V\ne0$、两个状态的 Franck–Condon 加权密度
$W_{\mathrm{sol}},W_{\mathrm{agg}}\ge-…$（这里显式假设 $0\le W_{\mathrm{agg}}$），以及显式桥前提
$M.\mathrm{rate}(B_e)=\gamma|V|^2W_e$（$e=\mathrm{sol},\mathrm{agg}$）。若左端条件
$B_{\mathrm{sol}}<B_{\mathrm{agg}}$ 成立，则：
1. 右端比较前提 $W_{\mathrm{agg}}<W_{\mathrm{sol}}$ 被推出；
2. 两侧的非辐射速率比较互相一致（同一组数）；
3. 两侧的算符 $\Phi$ 比较是同一个结论；
4. 两个判据互相等价；且两侧的 $\Phi$ 值逐态相等。

该定理不声称两套完整理论等价，也不声称 $B_{\mathrm{access}}$ 与 $W$ 是同一物理量；桥前提失效时见
`ChemRelation.fixedW_bridge_fails`。

[English] **Main result (conditional result equivalence).** Let the left shared parameter group be `M`
(its structure fields carry $k_r>0$, $A_{nr}>0$, $T>0$ and $k_B>0$), the right constant prefactor
$\gamma>0$ and nonzero coupling $V\ne0$, the Franck–Condon-weighted densities
$W_{\mathrm{sol}},W_{\mathrm{agg}}$ (explicitly $0\le W_{\mathrm{agg}}$), and let the explicit bridge
premise $M.\mathrm{rate}(B_e)=\gamma|V|^2W_e$ ($e=\mathrm{sol},\mathrm{agg}$) hold. If the left condition
$B_{\mathrm{sol}}<B_{\mathrm{agg}}$ holds, then:
1. the right comparison premise $W_{\mathrm{agg}}<W_{\mathrm{sol}}$ is derived;
2. the nonradiative-rate comparisons on both sides agree (the same numbers);
3. the quantum-yield comparisons on both sides are the same conclusion;
4. the two criteria are equivalent and the two $\Phi$ values agree state by state.

The theorem does not claim that the two full theories are equivalent, nor that $B_{\mathrm{access}}$ and
$W$ are the same physical quantity; for failure of the bridge see `ChemRelation.fixedW_bridge_fails`.
-/
theorem Result
    (M : RACI.SharedParams) (γ V Wsol Wagg Bsol Bagg : ℝ)
    (hγ : 0 < γ) (hV : V ≠ 0) (hWagg : 0 ≤ Wagg)
    (hidSol : RateIdentification M Bsol γ V Wsol)
    (hidAgg : RateIdentification M Bagg γ V Wagg)
    (hB : Bsol < Bagg) :
    Wagg < Wsol ∧
    NCVR.nonradiativeRate γ V Wagg < NCVR.nonradiativeRate γ V Wsol ∧
    M.rate Bagg < M.rate Bsol ∧
    NCVR.quantumYield M.kr (NCVR.nonradiativeRate γ V Wsol) <
      NCVR.quantumYield M.kr (NCVR.nonradiativeRate γ V Wagg) ∧
    M.yieldAt Bsol < M.yieldAt Bagg ∧
    M.yieldAt Bsol = NCVR.quantumYield M.kr (NCVR.nonradiativeRate γ V Wsol) ∧
    M.yieldAt Bagg = NCVR.quantumYield M.kr (NCVR.nonradiativeRate γ V Wagg) ∧
    (Bsol < Bagg ↔ Wagg < Wsol) := by
  have hrateL : M.rate Bagg < M.rate Bsol :=
    (RACI.raci_mechanism_of_shared M hB).1
  have hyieldL : M.yieldAt Bsol < M.yieldAt Bagg :=
    (RACI.raci_mechanism_of_shared M hB).2
  have hWlt : Wagg < Wsol := by
    apply fc_lt_of_ncvrRate_lt hγ hV
    unfold RateIdentification at hidSol hidAgg
    rw [hidSol, hidAgg] at hrateL
    exact hrateL
  have hWsol_pos : 0 < Wsol := lt_of_le_of_lt hWagg hWlt
  have hNcvrLt : NCVR.nonradiativeRate γ V Wagg < NCVR.nonradiativeRate γ V Wsol :=
    NCVR.nonradiativeRate_aggregation_lt hγ hV hWagg hWlt
  have hNcvrYield :
      NCVR.quantumYield M.kr (NCVR.nonradiativeRate γ V Wsol) <
        NCVR.quantumYield M.kr (NCVR.nonradiativeRate γ V Wagg) :=
    (NCVR.goldenRuleRateRelations γ V Wagg Wsol M.kr hγ hV hWagg hWsol_pos hWlt M.kr_pos).2.2
  have hEqSol : M.yieldAt Bsol = NCVR.quantumYield M.kr (NCVR.nonradiativeRate γ V Wsol) :=
    yieldAt_eq_ncvr M hidSol
  have hEqAgg : M.yieldAt Bagg = NCVR.quantumYield M.kr (NCVR.nonradiativeRate γ V Wagg) :=
    yieldAt_eq_ncvr M hidAgg
  have hIff : Bsol < Bagg ↔ Wagg < Wsol :=
    barrier_iff_fc M hγ hV hWagg hidSol hidAgg
  exact ⟨hWlt, hNcvrLt, hrateL, hNcvrYield, hyieldL, hEqSol, hEqAgg, hIff⟩

/-- 桥前提 BR2 在具体参数上的非空见证：取 `M = RACI.unitShared`、$B_{\mathrm{sol}}=0$、
$B_{\mathrm{agg}}=1$、$\gamma=V=1$、$W_{\mathrm{sol}}=1$ 与
$W_{\mathrm{agg}}=\exp(-1)$，两侧速率逐态相等。
    
    A nonempty concrete witness for bridge premise BR2: with `M = RACI.unitShared`,
    $B_{\mathrm{sol}}=0$, $B_{\mathrm{agg}}=1$, $\gamma=V=1$, $W_{\mathrm{sol}}=1$ and
    $W_{\mathrm{agg}}=\exp(-1)$, the rates agree state by state. -/
theorem witness_bridge :
    RateIdentification RACI.unitShared 0 1 1 1 ∧
    RateIdentification RACI.unitShared 1 1 1 (Real.exp (-1)) ∧
    0 ≤ Real.exp (-1) := by
  have hL0 : RACI.unitShared.rate 0 = (1 : ℝ) := by
    simp [RACI.SharedParams.rate, RACI.SharedParams.kB, RACI.nonradiativeRate,
      RACI.unitShared, RACI.SharedParams.ofRaw, RACI.unitConstants]
  have hR0 : NCVR.nonradiativeRate 1 1 1 = (1 : ℝ) := by
    simp [NCVR.nonradiativeRate, NCVR.absSq]
  have hL1 : RACI.unitShared.rate 1 = Real.exp (-1) := by
    simp [RACI.SharedParams.rate, RACI.SharedParams.kB, RACI.nonradiativeRate,
      RACI.unitShared, RACI.SharedParams.ofRaw, RACI.unitConstants]
  have hR1 : NCVR.nonradiativeRate 1 1 (Real.exp (-1)) = Real.exp (-1) := by
    simp [NCVR.nonradiativeRate, NCVR.absSq]
  refine ⟨?_, ?_, ?_⟩
  · unfold RateIdentification
    rw [hL0, hR0]
  · unfold RateIdentification
    rw [hL1, hR1]
  · exact le_of_lt (Real.exp_pos (-1))

/-- 具体见证：`ChemRelation.Result` 在 `witness_bridge` 的数值上实例化。非空见证同时证明主定理的
    假设类非空、结论在具体点上是非平凡严格不等式。
    
    Concrete witness: `ChemRelation.Result` instantiates at the values of `witness_bridge`. The
    non-vacuous witness proves that the main theorem's hypothesis class is nonempty and that its
    conclusion is a nontrivial strict inequality at concrete points. -/
theorem witness_Result :
    RACI.unitShared.rate 1 < RACI.unitShared.rate 0 ∧
    (Real.exp (-1) < (1 : ℝ)) ∧
    NCVR.quantumYield RACI.unitShared.kr (NCVR.nonradiativeRate 1 1 1) <
      NCVR.quantumYield RACI.unitShared.kr (NCVR.nonradiativeRate 1 1 (Real.exp (-1))) := by
  have h := Result RACI.unitShared 1 1 1 (Real.exp (-1)) 0 1
    one_pos one_ne_zero (witness_bridge.2.2) witness_bridge.1 witness_bridge.2.1 zero_lt_one
  rcases h with ⟨hW, hNcvrlt, hLlt, hNyield, hLyield, hEqSol, hEqAgg, hIff⟩
  exact ⟨hLlt, hW, hNyield⟩

/-- 桥前提的非平凡性：若两个物态使用同一个 $W$，则左端严格降低势垒时的速率比较无法被右端
    （相同 $W$ 给出相同速率）识别。这说明桥前提要求在聚集相改变 $W$，不是空洞的恒等式。
    
    Nontriviality of the bridge: if the two states use the same $W$, then the left strict rate
    decrease under a higher barrier cannot be identified by the right-hand rate (the same $W$ gives the
    same rate). Hence the bridge requires $W$ to change in the aggregate; it is not a vacuous identity. -/
theorem no_common_W_identification (M : RACI.SharedParams) {Bsol Bagg γ V W : ℝ}
    (hB : Bsol < Bagg)
    (hidSol : RateIdentification M Bsol γ V W)
    (hidAgg : RateIdentification M Bagg γ V W) : False := by
  have hrate : M.rate Bagg < M.rate Bsol :=
    (RACI.raci_mechanism_of_shared M hB).1
  unfold RateIdentification at hidSol hidAgg
  rw [hidSol, hidAgg] at hrate
  exact lt_irrefl _ hrate

/-- 可区分性见证：在具体参数 `M = RACI.unitShared`、$B_{\mathrm{sol}}=0$、$B_{\mathrm{agg}}=1$、
$\gamma=V=1$ 上，两个物态不可能同时满足同一个 $W$ 的桥识别。这正是“桥前提失效时两侧可区分”的
形式化见证：左端预测势垒驱动的严格速率下降，右端在固定 $W$ 下预测速率不变。
    
    Distinguishability witness: for the concrete parameters `M = RACI.unitShared`, $B_{\mathrm{sol}}=0$,
    $B_{\mathrm{agg}}=1$ and $\gamma=V=1$, the two states cannot simultaneously satisfy the bridge
    identification with the same $W$. This formalizes "the two sides are distinguishable when the bridge
    premise fails": the left predicts a barrier-driven strict rate decrease while the right, with fixed
    $W$, predicts no change. -/
theorem fixedW_bridge_fails :
    ¬ (RateIdentification RACI.unitShared 0 1 1 1 ∧
       RateIdentification RACI.unitShared 1 1 1 1) := by
  intro h
  exact no_common_W_identification (M := RACI.unitShared) zero_lt_one h.1 h.2

end ChemRelation
