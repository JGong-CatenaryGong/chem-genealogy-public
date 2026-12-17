import Definitions

/-!
# 关系桥引理 / Bridge lemmas for the relation

【中文】本模块证明关系主定理所需的桥引理：
1. `yieldCore_resultEquivalence`：两侧量子产额映射相同，且“非辐射速率下降 ⇒ Φ 上升”的单调性结果一致；
2. `barrier_iff_fc`：在显式桥前提 BR2 下，左端可达势垒判据与右端 Franck–Condon 密度判据互相等价；
3. 若干把两侧速率/产额对齐的辅助等式。

[English] This module proves the bridge lemmas needed by the relation's main theorem:
1. `yieldCore_resultEquivalence`: the two quantum-yield maps coincide and both sides state the same
   monotonicity result "decreasing nonradiative rate implies increasing Φ";
2. `barrier_iff_fc`: under the explicit bridge premise BR2, the left access-barrier criterion and the
   right Franck–Condon-density criterion are equivalent;
3. auxiliary equalities aligning rates and yields on both sides.
-/

namespace ChemRelation

/-- 两侧的量子产额映射逐点相同（定义性恒等式）。
    
    The two quantum-yield maps agree pointwise (definitional identity). -/
theorem quantumYield_agree (kr knr : ℝ) :
    RACI.quantumYield kr knr = NCVR.quantumYield kr knr := rfl

/-- 无条件的结果等价：在共享正辐射速率 `k_r` 与 `0 < knr₁ < knr₂` 下，两端接口都证明同一个
    量子产额比较 `Φ(k_r,knr₂) < Φ(k_r,knr₁)`（同一量、同一结论）。
    
    Unconditional result equivalence: with a shared positive radiative rate `k_r` and
    `0 < knr₁ < knr₂`, both interfaces prove the same quantum-yield comparison
    `Φ(k_r,knr₂) < Φ(k_r,knr₁)` (same quantity, same conclusion). -/
theorem yieldCore_resultEquivalence (kr knr₁ knr₂ : ℝ) (hkr : 0 < kr) (hknr₁ : 0 < knr₁)
    (h : knr₁ < knr₂) :
    RACI.quantumYield kr knr₂ < RACI.quantumYield kr knr₁ ∧
    NCVR.quantumYield kr knr₂ < NCVR.quantumYield kr knr₁ := by
  refine ⟨?_, ?_⟩
  · exact RACI.quantumYield_lt_of_knr_lt hkr hknr₁ h
  · exact NCVR.quantumYield_increases hkr (le_of_lt hknr₁) h

/-- 把右端非辐射速率的严格比较还原为 Franck–Condon 加权密度的严格比较（需要 `γ > 0` 与 `V ≠ 0`）。
    
    Reduce a strict comparison of right-hand nonradiative rates to a strict comparison of
    Franck–Condon-weighted densities (requires `γ > 0` and `V ≠ 0`). -/
theorem fc_lt_of_ncvrRate_lt {γ V Wagg Wsol : ℝ} (hγ : 0 < γ) (hV : V ≠ 0)
    (h : NCVR.nonradiativeRate γ V Wagg < NCVR.nonradiativeRate γ V Wsol) :
    Wagg < Wsol := by
  unfold NCVR.nonradiativeRate NCVR.absSq at h
  have hpos : 0 < γ * V ^ 2 := mul_pos hγ (sq_pos_of_ne_zero hV)
  exact (mul_lt_mul_iff_of_pos_left hpos).mp h

/-- 桥前提 BR2 把左端产额与右端产额对齐：`M.yieldAt B = k_r/(k_r + γ|V|²W)`。
    
    Bridge premise BR2 aligns the left yield with the right yield:
    `M.yieldAt B = k_r/(k_r + γ|V|²W)`. -/
theorem yieldAt_eq_ncvr (M : RACI.SharedParams) {γ V W B : ℝ}
    (hid : RateIdentification M B γ V W) :
    M.yieldAt B = NCVR.quantumYield M.kr (NCVR.nonradiativeRate γ V W) := by
  unfold RateIdentification at hid
  unfold RACI.SharedParams.yieldAt
  rw [hid]
  rfl

/-- 在桥前提 BR2 下，左端的可达势垒判据与右端的 Franck–Condon 密度判据等价：
    `B_sol < B_agg ↔ W_agg < W_sol`。右端要求 `0 ≤ W_agg` 才能把速率比较还原为密度比较。
    
    Under bridge premise BR2, the left access-barrier criterion and the right Franck–Condon-density
    criterion are equivalent: `B_sol < B_agg ↔ W_agg < W_sol`. The right-to-left part uses
    `0 ≤ W_agg` to obtain the density comparison from the rate comparison. -/
theorem barrier_iff_fc (M : RACI.SharedParams) {γ V Wsol Wagg Bsol Bagg : ℝ}
    (hγ : 0 < γ) (hV : V ≠ 0) (hWagg : 0 ≤ Wagg)
    (hidSol : RateIdentification M Bsol γ V Wsol)
    (hidAgg : RateIdentification M Bagg γ V Wagg) :
    Bsol < Bagg ↔ Wagg < Wsol := by
  constructor
  · intro hB
    have hrate : M.rate Bagg < M.rate Bsol :=
      (RACI.raci_mechanism_of_shared M hB).1
    unfold RateIdentification at hidSol hidAgg
    rw [hidSol, hidAgg] at hrate
    exact fc_lt_of_ncvrRate_lt hγ hV hrate
  · intro hW
    have hrate : NCVR.nonradiativeRate γ V Wagg < NCVR.nonradiativeRate γ V Wsol :=
      NCVR.nonradiativeRate_aggregation_lt hγ hV hWagg hW
    unfold RateIdentification at hidSol hidAgg
    rw [← hidAgg, ← hidSol] at hrate
    have hrate' :
        RACI.nonradiativeRate M.Anr Bagg M.kB M.T <
          RACI.nonradiativeRate M.Anr Bsol M.kB M.T := by
      simpa [RACI.SharedParams.rate] using hrate
    exact (RACI.nonradiativeRate_lt_iff M.Anr_pos M.kB_pos M.T_pos).mp hrate'

end ChemRelation

namespace ChemRelation

/-- 桥前提 BR2 使两侧的速率比较成为同一命题：左端速率比较与右端速率比较等价。
    
    Bridge premise BR2 makes the rate comparisons on the two sides the same proposition: the left rate
    comparison is equivalent to the right rate comparison. -/
theorem rate_comparison_iff (M : RACI.SharedParams) {γ V Wsol Wagg Bsol Bagg : ℝ}
    (hidSol : RateIdentification M Bsol γ V Wsol)
    (hidAgg : RateIdentification M Bagg γ V Wagg) :
    (M.rate Bagg < M.rate Bsol) ↔
      (NCVR.nonradiativeRate γ V Wagg < NCVR.nonradiativeRate γ V Wsol) := by
  unfold RateIdentification at hidSol hidAgg
  rw [hidSol, hidAgg]

/-- 桥前提 BR2 使两侧的量子产额比较成为同一命题：左端 `M.yieldAt` 比较与右端
    `NCVR.quantumYield` 比较等价。
    
    Bridge premise BR2 makes the quantum-yield comparisons on the two sides the same proposition: the
    left `M.yieldAt` comparison is equivalent to the right `NCVR.quantumYield` comparison. -/
theorem yield_comparison_iff (M : RACI.SharedParams) {γ V Wsol Wagg Bsol Bagg : ℝ}
    (hidSol : RateIdentification M Bsol γ V Wsol)
    (hidAgg : RateIdentification M Bagg γ V Wagg) :
    (M.yieldAt Bsol < M.yieldAt Bagg) ↔
      (NCVR.quantumYield M.kr (NCVR.nonradiativeRate γ V Wsol) <
        NCVR.quantumYield M.kr (NCVR.nonradiativeRate γ V Wagg)) := by
  rw [yieldAt_eq_ncvr M hidSol, yieldAt_eq_ncvr M hidAgg]

end ChemRelation
