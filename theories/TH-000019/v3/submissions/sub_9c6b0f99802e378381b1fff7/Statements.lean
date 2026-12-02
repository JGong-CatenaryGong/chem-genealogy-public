import Proofs

/-!
# Noncompetitive inhibition (NCOMP, TH-000019, v3): card statements

The theorems in this file are the Theory-Card statements, instantiated under the
card's positivity regime `0 < V, K, S, α`:

1. `noncompetitive_rate_of_mixed_diagonal` — the pure noncompetitive rate
   `v = (V/α) · S / (K + S)` is obtained from the mixed-inhibition law by
   taking `α = β` (the card's primary claim).
2. `mixed_diagonal_apparent_mm` / `noncompetitive_apparent_parameters` — on
   this diagonal the apparent maximum velocity becomes `V / α` and the
   apparent Michaelis constant remains `K`: the rate law is the
   Michaelis-Menten law with `V' = V/α`, `K' = K`.
3. `noncompetitive_half_saturation` / `noncompetitive_asymptote` — the
   operational content of the apparent parameters: half-saturation at `S = K`
   and the substrate asymptote `V / α`.
4. `inhibited_rate_lt_uninhibited` — an inhibitor with `α > 1` strictly
   lowers the rate (the description's "lowers catalytic capacity").

The card-facing theorems deliberately carry the full positivity bundle
`0 < V, K, S, α` even when a proof only needs part of it: the hypotheses
document the card's declared regime and keep the theorem signatures uniform.
The unused-variable linter is therefore disabled for this file.

中文提要：本文件陈述理论卡的命题，均在卡片正性区域 `0 < V, K, S, α` 下实例化：
主定理——混合抑制律取 `α = β` 得纯非竞争速率 `v = (V/α)S/(K+S)`；
表观参数——表观最大速率变为 `V/α`、表观 Michaelis 常数仍为 `K`；
语义锚定——`S = K` 处半饱和、`S → ∞` 渐近 `V/α`；
抑制比较——`α > 1` 时速率严格降低。
卡片对应定理刻意保留完整的正性假设组，即使个别证明只用其中一部分；
这些假设记录卡片声明的正性区域并保持定理签名统一，故本文件关闭未使用变量检查。
-/

set_option linter.unusedVariables false

namespace NCOMP

/-- **Card statement (primary).** For positive `V, K, S, α`, the pure
noncompetitive rate `v = (V/α) · S / (K + S)` is obtained from the
mixed-inhibition law by taking `α = β`. -/
theorem noncompetitive_rate_of_mixed_diagonal {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    mixedRate V K S α α = noncompetitiveRate V K S α :=
  mixedRate_diag_eq_noncompetitiveRate V K S α (ne_of_gt hα)
    (ne_of_gt (add_pos hK hS))

/-- **Card statement.** On the diagonal `α = β` the apparent maximum velocity
becomes `V / α` and the apparent Michaelis constant remains `K`: the mixed law
is the Michaelis-Menten law with `V' = V/α` and `K' = K`. -/
theorem mixed_diagonal_apparent_mm {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    mixedRate V K S α α = mmRate (V / α) K S :=
  (mixedRate_eq_mmRate V K S α α (ne_of_gt hα)).trans
    (congrArg (fun t => mmRate (apparentVmax V α) t S) (apparentKm_diag K α (ne_of_gt hα)))

/-- **Card statement.** Apparent parameters of the pure noncompetitive rate:
the apparent Michaelis constant `apparentKm K α α` is exactly the original `K`,
and the noncompetitive rate is the Michaelis-Menten law with apparent maximum
velocity `apparentVmax V α = V / α`. -/
theorem noncompetitive_apparent_parameters {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 0 < α) :
    apparentKm K α α = K ∧
      noncompetitiveRate V K S α = mmRate (apparentVmax V α) (apparentKm K α α) S :=
  ⟨apparentKm_diag K α (ne_of_gt hα),
    noncompetitiveRate_eq_mmRate V K S α (ne_of_gt hα)⟩

/-- **Operational anchor.** Half-saturation: at substrate concentration `S = K`
the pure noncompetitive rate is exactly half of its apparent maximum velocity
`V / α`. -/
theorem noncompetitive_half_saturation {V K α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hα : 0 < α) :
    noncompetitiveRate V K K α = apparentVmax V α / 2 :=
  noncompetitiveRate_half V K α (ne_of_gt hK)

/-- **Operational anchor.** The apparent maximum velocity `V / α` is the
substrate asymptote of the pure noncompetitive rate. -/
theorem noncompetitive_asymptote {V K α : ℝ}
    (hK : 0 < K) (hα : 0 < α) :
    Filter.Tendsto (fun S => noncompetitiveRate V K S α) Filter.atTop
      (nhds (apparentVmax V α)) :=
  noncompetitiveRate_tendsto V K α

/-- **Inhibition comparison.** An inhibitor with factor `α > 1` strictly
lowers the rate relative to the uninhibited Michaelis-Menten law with the same
`V, K, S` (the description's "lowers catalytic capacity"). -/
theorem inhibited_rate_lt_uninhibited {V K S α : ℝ}
    (hV : 0 < V) (hK : 0 < K) (hS : 0 < S) (hα : 1 < α) :
    noncompetitiveRate V K S α < mmRate V K S :=
  noncompetitiveRate_lt_mmRate V K S α hV hK hS hα

end NCOMP
