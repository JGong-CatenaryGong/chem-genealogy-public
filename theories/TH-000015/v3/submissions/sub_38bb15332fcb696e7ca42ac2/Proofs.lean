/-
  ChemRelation — bridge algebra for TH-000015 (Competitive Inhibition) versus
  TH-000020 (Quasi-Steady-State Approximation).

  This module discharges the purely algebraic bridge lemmas used by the main
  comparison theorems in `Statements.lean`:

  * positivity of the shared parameters `V`, `K` inherited from the QSSA
    mechanism through the explicit bridge fields `V_eq`, `K_eq`;
  * the QSSA card's own rate is its Michaelis–Menten closed form
    (`QSSA.Mechanism.qssaRate_eq_mmRate`) and that closed form is, under the
    bridge, the shared `COMP.mmRate V K ·` (`rightRate_eq_shared`);
  * the competitive rate at `α = 1` is the shared uninhibited form
    (`leftRate_of_alpha_eq_one`, from `COMP.competitiveRate_one_eq_mmRate`);
  * the apparent-parameter decode: the competitive rate is the shared
    Michaelis–Menten form with Michaelis constant `α·K`
    (`leftRate_eq_mm_apparent`, `leftApparentKm_eq_decodedKm`) and it is the
    QSSA closed form with the same decoded constant
    (`leftRate_eq_decoded_qssa_form`).

  All statements are conditional on the explicit bridge `MatchedBridge`; none is
  taken as a global assumption.  Toolchain: leanprover/lean4:v4.36.0, kernel-1.0.0.
-/
import Definitions

namespace ChemRelation

namespace MatchedBridge

variable (B : MatchedBridge)

/-- 桥前提 B2 的推论（中文）：`V > 0`。

Bridge premise B2 consequence: `V > 0`. -/
theorem V_pos : 0 < B.V := by
  rw [B.V_eq]
  exact B.M.Vmax_pos

/-- 桥前提 B2 的推论（中文）：`K > 0`。

Bridge premise B2 consequence: `K > 0`. -/
theorem K_pos : 0 < B.K := by
  rw [B.K_eq]
  exact B.M.Km_pos

/-- 左侧表观最大速率等于共享的 `V`（中文）：`COMP.apparentVmax V 1 = V`。

The left apparent maximum velocity is the shared `V`:
`COMP.apparentVmax V 1 = V`. -/
theorem leftApparentVmax_eq : B.leftApparentVmax = B.V :=
  COMP.apparentVmax_one B.V

/-- 左侧表观 Michaelis 常数就是解码常数 `α·K`（中文）：
`COMP.apparentKm K α 1 = α·K`。

The left apparent Michaelis constant is the decoded constant `α·K`:
`COMP.apparentKm K α 1 = α·K`. -/
theorem leftApparentKm_eq_decodedKm : B.leftApparentKm = B.decodedKm := by
  unfold leftApparentKm decodedKm
  exact COMP.apparentKm_one B.K B.alpha

/-- 右端 QSSA 速率等于其 Michaelis–Menten 闭式（中文）：直接取自已接受的
`QSSA.Mechanism.qssaRate_eq_mmRate`。

The QSSA rate collapses to its Michaelis–Menten closed form; this is the
accepted `QSSA.Mechanism.qssaRate_eq_mmRate`. -/
theorem rightRate_eq_qssa_mmRate (S : ℝ) : B.rightRate S = B.M.mmRate S := by
  unfold rightRate
  exact QSSA.Mechanism.qssaRate_eq_mmRate B.M S

/-- 桥下的速率一致性（中文）：在 `V = M.Vmax`、`K = M.Km` 下，QSSA 速率就是共享的
未抑制 Michaelis–Menten 速率 `V·S/(K+S)`。

Bridge-level rate identification: under `V = M.Vmax` and `K = M.Km` the QSSA
rate is the shared uninhibited Michaelis–Menten rate `V·S/(K+S)`. -/
theorem rightRate_eq_shared (S : ℝ) : B.rightRate S = B.sharedMmRate S := by
  rw [B.rightRate_eq_qssa_mmRate S]
  unfold QSSA.Mechanism.mmRate sharedMmRate COMP.mmRate
  rw [← B.V_eq, ← B.K_eq]

/-- `α = 1`（零抑制剂切片）时左侧速率等于共享未抑制速率（中文）。

At `α = 1` (the zero-inhibitor slice) the competitive rate is the shared
uninhibited rate. -/
theorem leftRate_of_alpha_eq_one (S : ℝ) (hα : B.alpha = 1) :
    B.leftRate S = B.sharedMmRate S := by
  unfold leftRate sharedMmRate
  rw [hα]
  exact COMP.competitiveRate_one_eq_mmRate B.V B.K S

/-- 表观参数解码（中文）：竞争性速率就是以表观 Michaelis 常数 `α·K` 为参数的
Michaelis–Menten 形式。

Apparent-parameter decode: the competitive rate is the Michaelis–Menten form
with apparent Michaelis constant `α·K`. -/
theorem leftRate_eq_mm_apparent (S : ℝ) :
    B.leftRate S = COMP.mmRate B.V (B.alpha * B.K) S := by
  have h := COMP.competitiveRate_eq_mmRate B.V B.K S B.alpha
  rw [COMP.apparentVmax_one, COMP.apparentKm_one] at h
  exact h

/-- 表观参数解码的 QSSA 表述（中文）：竞争性速率就是 QSSA 闭式
`V_max·S/(K_m+S)` 在 `V_max := M.Vmax`、`K_m := α·K` 处的取值。

QSSA form of the decode: the competitive rate is the QSSA closed form
`V_max·S/(K_m+S)` evaluated at `V_max := M.Vmax` and `K_m := α·K`. -/
theorem leftRate_eq_decoded_qssa_form (S : ℝ) :
    B.leftRate S = B.M.Vmax * S / (B.decodedKm + S) := by
  unfold leftRate COMP.competitiveRate decodedKm
  rw [← B.V_eq]

end MatchedBridge

end ChemRelation
