/-
  Helper lemmas for the conditional composition between TH-000253 (AIEDYN)
  and TH-000010 (RACI).

  The main facts proved here are:

  * the two aggregation criteria are equivalent under `RateBridge`:
    `ν_agg < ν_sol ↔ B_sol < B_agg` (the left-to-right direction uses
    AIEDYN's hazard inequality and RACI's bidirectional rate criterion; the
    right-to-left direction uses RACI's barrier monotonicity, the rate bridge,
    and positivity of the AIEDYN passage probability);
  * the bridge is jointly satisfiable: `canonicalRateBridge` constructs, for
    every left aggregation scenario and every positive `k_B`, `T`, `k_r`, a
    positive prefactor `A_nr` and barriers `B_sol < B_agg` satisfying the bridge.

  此处证明 `RateBridge` 下两条聚集判据的等价，以及桥的可满足性：典范构造
  `canonicalRateBridge` 对每个左侧聚集情形与每个正的 `k_B`、`T`、`k_r` 给出
  满足桥的正前因子 `A_nr` 与势垒 `B_sol < B_agg`。
-/
import Definitions

noncomputable section

namespace ChemRelation

/-- `1 - exp(-γ)` is positive for `γ > 0`. -/
lemma one_sub_exp_neg_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < 1 - Real.exp (-γ) := by
  have h : Real.exp (-γ) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  linarith

/-- **Left aggregation inequality implies the RACI barrier order.**  If the
two states share `γ > 0` and `0 < ν_agg < ν_sol`, and the rate bridge identifies
the RACI nonradiative rates with the AIEDYN hazards, then AIEDYN's hazard
inequality gives `k_nr(Bagg) < k_nr(Bsol)`, and RACI's bidirectional criterion
gives `B_sol < B_agg`.

  左侧聚集不等式推出 RACI 势垒序：共享 `γ > 0` 且 `0 < ν_agg < ν_sol`，在速率桥
  识别下，AIEDYN 风险率不等式给出 `k_nr(Bagg) < k_nr(Bsol)`，再由 RACI 双向判据
  得到 `B_sol < B_agg`。 -/
lemma hazard_lt_to_barrier_lt {γ νsol νagg Anr Bsol Bagg kr kB T : ℝ}
    (hγ : 0 < γ) (hνagg : 0 < νagg) (hlt : νagg < νsol)
    (B : RateBridge γ νsol νagg Anr Bsol Bagg kr kB T) :
    Bsol < Bagg := by
  have hleft : AIEDYN.funnelHazard νagg γ < AIEDYN.funnelHazard νsol γ :=
    AIEDYN.hazard_agg_lt_sol hγ hνagg hlt
  have hrate :
      RACI.nonradiativeRate Anr Bagg kB T <
        RACI.nonradiativeRate Anr Bsol kB T := by
    calc
      RACI.nonradiativeRate Anr Bagg kB T = AIEDYN.funnelHazard νagg γ :=
        B.rate_agg_eq
      _ < AIEDYN.funnelHazard νsol γ := hleft
      _ = RACI.nonradiativeRate Anr Bsol kB T := B.rate_sol_eq.symm
  exact (RACI.nonradiativeRate_lt_iff B.Anr_pos B.kB_pos B.T_pos).mp hrate

/-- **RACI barrier order implies the left aggregation inequality.**  Under the
rate bridge, a strict increase of the RACI access barrier gives the strict
decrease of the nonradiative rate, hence the strict decrease of the AIEDYN
hazard; positivity of `1 - exp(-γ)` then cancels the common passage probability
and yields `ν_agg < ν_sol`.

  在速率桥下，RACI 可达势垒严格增大给出非辐射速率严格下降，从而给出
  AIEDYN 风险率严格下降；由 `1 - exp(-γ) > 0` 消去公共通过概率即得
  `ν_agg < ν_sol`。 -/
lemma barrier_lt_to_hazard_lt {γ νsol νagg Anr Bsol Bagg kr kB T : ℝ}
    (B : RateBridge γ νsol νagg Anr Bsol Bagg kr kB T) (hbar : Bsol < Bagg) :
    AIEDYN.funnelHazard νagg γ < AIEDYN.funnelHazard νsol γ := by
  have hrate :
      RACI.nonradiativeRate Anr Bagg kB T <
        RACI.nonradiativeRate Anr Bsol kB T :=
    RACI.nonradiativeRate_lt_of_barrier_lt B.Anr_pos B.kB_pos B.T_pos hbar
  calc
    AIEDYN.funnelHazard νagg γ = RACI.nonradiativeRate Anr Bagg kB T :=
      B.rate_agg_eq.symm
    _ < RACI.nonradiativeRate Anr Bsol kB T := hrate
    _ = AIEDYN.funnelHazard νsol γ := B.rate_sol_eq

/-- **Equivalence of the two aggregation criteria under the rate bridge.**
For positive `γ` and `ν_agg`, the AIEDYN criterion `ν_agg < ν_sol` and the RACI
criterion `B_sol < B_agg` are equivalent when the two rates are identified at
both states.

  在速率桥下两条聚集判据等价：对正的 `γ` 与 `ν_agg`，AIEDYN 判据
  `ν_agg < ν_sol` 与 RACI 判据 `B_sol < B_agg` 等价。 -/
lemma criterion_iff {γ νsol νagg Anr Bsol Bagg kr kB T : ℝ}
    (hγ : 0 < γ) (hνagg : 0 < νagg)
    (B : RateBridge γ νsol νagg Anr Bsol Bagg kr kB T) :
    (νagg < νsol) ↔ (Bsol < Bagg) := by
  constructor
  · intro hlt
    exact hazard_lt_to_barrier_lt hγ hνagg hlt B
  · intro hbar
    have hleft : AIEDYN.funnelHazard νagg γ < AIEDYN.funnelHazard νsol γ :=
      barrier_lt_to_hazard_lt B hbar
    have hp : 0 < AIEDYN.passageProb γ := AIEDYN.passageProb_pos hγ
    have hmul :
        νagg * AIEDYN.passageProb γ < νsol * AIEDYN.passageProb γ := by
      simpa [AIEDYN.funnelHazard] using hleft
    exact (mul_lt_mul_iff_of_pos_right hp).mp hmul

/-- **Canonical bridge construction.**  For any `γ > 0`, `0 < ν_agg < ν_sol`,
and positive `k_B`, `T`, `k_r`, the rate bridge is satisfiable: take
`A_nr = ν_sol`, `B_sol = -(k_B T) log(1 - exp(-γ))`, and
`B_agg = B_sol + (k_B T) log(ν_sol/ν_agg)`.  Then the two RACI rates equal the
two AIEDYN hazards.  This is a representation of the left aggregation scenario
inside the right rate model; it does not assert that the access barrier is
physically this expression.

  **典范桥构造。** 对任意 `γ > 0`、`0 < ν_agg < ν_sol` 及正的 `k_B`、`T`、`k_r`，
  取 `A_nr = ν_sol`、`B_sol = -(k_B T) log(1 - exp(-γ))`、
  `B_agg = B_sol + (k_B T) log(ν_sol/ν_agg)`，则两条 RACI 速率等于两条 AIEDYN
  风险率。这是左侧聚集情形在右侧速率模型中的一种表示，不声称可达势垒在物理上
  等于该表达式。 -/
lemma canonicalRateBridge {γ νsol νagg kB T kr : ℝ}
    (hγ : 0 < γ) (hνagg : 0 < νagg) (hlt : νagg < νsol)
    (hkB : 0 < kB) (hT : 0 < T) (hkr : 0 < kr) :
    RateBridge γ νsol νagg νsol
      (canonicalBsol γ kB T)
      (canonicalBagg γ νsol νagg kB T)
      kr kB T := by
  have hνsol : 0 < νsol := lt_trans hνagg hlt
  have hpos : 0 < 1 - Real.exp (-γ) := one_sub_exp_neg_pos hγ
  have hratio : 0 < νsol / νagg := div_pos hνsol hνagg
  have hkT : 0 < kB * T := mul_pos hkB hT
  refine ⟨hkr, hνsol, hkB, hT, ?_, ?_⟩
  · -- Solution state: `A_nr * exp(-B_sol/(k_B T)) = ν_sol * (1 - exp(-γ))`.
    unfold RACI.nonradiativeRate AIEDYN.funnelHazard AIEDYN.passageProb
      AIEDYN.pdia canonicalBsol
    have hexp :
        -((-(kB * T) * Real.log (1 - Real.exp (-γ))) / (kB * T)) =
          Real.log (1 - Real.exp (-γ)) := by
      field_simp [ne_of_gt hkT]
    rw [hexp, Real.exp_log hpos]
  · -- Aggregate state: the extra barrier gap contributes `exp(-log(ν_sol/ν_agg))`.
    unfold RACI.nonradiativeRate AIEDYN.funnelHazard AIEDYN.passageProb
      AIEDYN.pdia canonicalBagg canonicalBsol
    have hexp :
        -((-(kB * T) * Real.log (1 - Real.exp (-γ)) +
            (kB * T) * Real.log (νsol / νagg)) / (kB * T)) =
          Real.log (1 - Real.exp (-γ)) - Real.log (νsol / νagg) := by
      field_simp [ne_of_gt hkT]
      ring
    rw [hexp, Real.exp_sub, Real.exp_log hpos, Real.exp_log hratio]
    field_simp [ne_of_gt hratio]

/-- The canonical bridge is non-vacuous and has the expected strict barrier
order; this also shows that the RACI barrier hypothesis is generated, not
assumed, by the left aggregation hypothesis under the rate bridge.

  典范桥非空并具有预期的严格势垒序；这也表明在速率桥下 RACI 的势垒假设由左侧
  聚集假设生成，而不是额外假设。 -/
lemma canonical_embedding {γ νsol νagg kB T kr : ℝ}
    (hγ : 0 < γ) (hνagg : 0 < νagg) (hlt : νagg < νsol)
    (hkB : 0 < kB) (hT : 0 < T) (hkr : 0 < kr) :
    ∃ (Anr Bsol Bagg : ℝ), 0 < Anr ∧ Bsol < Bagg ∧
      RateBridge γ νsol νagg Anr Bsol Bagg kr kB T := by
  have hνsol : 0 < νsol := lt_trans hνagg hlt
  have hB : RateBridge γ νsol νagg νsol
      (canonicalBsol γ kB T) (canonicalBagg γ νsol νagg kB T) kr kB T :=
    canonicalRateBridge hγ hνagg hlt hkB hT hkr
  exact ⟨νsol, canonicalBsol γ kB T, canonicalBagg γ νsol νagg kB T, hνsol,
    hazard_lt_to_barrier_lt hγ hνagg hlt hB, hB⟩

/-- **Naive pointwise identification is not a general bridge.**  If one instead
identifies the left attempt rate with the RACI prefactor (`A_nr = ν`) and the
Landau–Zener exponent with the RACI barrier exponent (`B_access = γ * k_B T`),
then the two rate expressions coincide only at `exp(-γ) = 1/2`, i.e. at
`γ = log 2`; for a general `γ` they differ by the replacement
`exp(-γ)` versus `1 - exp(-γ)`.  Moreover, such an identification conflicts with
RACI's shared-prefactor assumption when aggregation changes `ν`: a single
`A_nr` cannot equal two distinct attempt rates.  This is why `RateBridge`
identifies the rates directly and does not identify `ν` with `A_nr` or `γ`
with `B_access/(k_B T)`.

  若把左侧尝试速率识别为 RACI 前因子（`A_nr = ν`）并把 Landau–Zener 指数识别为
  RACI 势垒指数（`B_access = γ * k_B T`），则两个速率表达式仅在
  `exp(-γ) = 1/2`（即 `γ = log 2`）处相等；一般 `γ` 下二者相差
  `exp(-γ)` 与 `1 - exp(-γ)` 的替换。此外，当聚集改变 `ν` 时，这种识别与 RACI
  的共享前因子假设冲突：单个 `A_nr` 不能等于两个不同的尝试速率。因此
  `RateBridge` 直接识别速率，而不把 `ν` 识别为 `A_nr` 或把 `γ` 识别为
  `B_access/(k_B T)`。 -/
lemma naive_rate_equality_iff {ν γ kB T : ℝ} (hν : ν ≠ 0) (hkT : kB * T ≠ 0) :
    RACI.nonradiativeRate ν (γ * (kB * T)) kB T = AIEDYN.funnelHazard ν γ ↔
      Real.exp (-γ) = (1 : ℝ) / 2 := by
  unfold RACI.nonradiativeRate AIEDYN.funnelHazard AIEDYN.passageProb AIEDYN.pdia
  have hB : (γ * (kB * T)) / (kB * T) = γ := by
    rw [mul_div_cancel_right₀ γ hkT]
  rw [hB]
  constructor
  · intro h
    have h' : Real.exp (-γ) = 1 - Real.exp (-γ) := mul_left_cancel₀ hν h
    linarith
  · intro h
    rw [h]
    ring

/-- Under the naive identification, a single RACI prefactor cannot equal two
distinct AIEDYN attempt rates; this records the incompatibility with RACI's
shared-parameter assumption when aggregation changes `ν`.

  在朴素识别下，单个 RACI 前因子不能等于两个不同的 AIEDYN 尝试速率；这记录了
  当聚集改变 `ν` 时与 RACI 共享参数假设的不兼容。 -/
lemma no_shared_Anr_identification {νsol νagg : ℝ} (hneq : νagg ≠ νsol) :
    ¬ ∃ Anr : ℝ, Anr = νsol ∧ Anr = νagg := by
  rintro ⟨Anr, hsol, hagg⟩
  apply hneq
  rw [← hagg, hsol]

end ChemRelation

end
