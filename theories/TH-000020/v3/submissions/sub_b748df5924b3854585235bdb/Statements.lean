/-
  ChemRelation — statements for the `resultEquivalence` exploration between
  TH-000020 (Quasi-Steady-State Approximation) and TH-000022
  (Uncompetitive Inhibition).

  The relation asserted and proved is a result equivalence of the two
  substrate-saturation rate laws on the explicit bridge slice:

  * uninhibited slice (`α = 1`, `V = V_max`, `K = K_m`): the uncompetitive
    rate and the QSSA/Michaelis–Menten rate are the same function of `S ≥ 0`;
  * apparent-parameter slice (`V_max = V/α`, `K_m = K/α`): every
    uncompetitive rate is realised as a QSSA rate;
  * outside the slice (`α > 1`) the two rates are strictly separated, so the
    equivalence is falsifiable and the two theories are distinguishable.

  Concrete nonempty witnesses are supplied at the end of this module.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs

namespace ChemRelation

open ChemLean.Kernel

/-- Primary result statement.  It bundles the uninhibited equivalence, the
apparent-parameter reparametrization, the formal QSSA representation of every
uncompetitive rate, the strict separation for `α > 1`, and the
rapid-equilibrium zero-inhibitor specialization.

主结果声明：汇总未抑制等价、表观参数重参数化、任意反竞争速率的 QSSA 形式表示、
`α > 1` 时的严格分离，以及快速平衡零抑制剂特化。 -/
structure ResultStatement : Prop where
  /-- 未抑制等价：`α = 1`、`V = V_max`、`K = K_m` 时两侧速率相等。
  Uninhibited equivalence: at `α = 1`, `V = V_max`, `K = K_m` the two rates agree. -/
  uninhibited_equivalence :
    ∀ (M : QSSA.Mechanism) (b : UninhibitedMatch M) (S : ℝ), 0 ≤ S →
      QSSA.Mechanism.qssaRate M S = UNCOMP.uncompetitiveRate b.V b.K S b.alpha
  /-- 表观参数重参数化：`α ≠ 0` 时反竞争速率等于以 `V/α`、`K/α` 为参数的米氏速率。
  Apparent-parameter reparametrization: for `α ≠ 0` the uncompetitive rate is
  the Michaelis–Menten rate with parameters `V/α`, `K/α`. -/
  apparent_reparametrization :
    ∀ (V K S alpha : ℝ), alpha ≠ 0 →
      UNCOMP.uncompetitiveRate V K S alpha = (V / alpha) * S / (K / alpha + S)
  /-- QSSA 形式表示：任意正参数反竞争速率都是某个 QSSA 机理的速率。
  QSSA representation: every positive-parameter uncompetitive rate is the rate
  of some QSSA mechanism. -/
  qssa_representation :
    ∀ (V K S alpha : ℝ), 0 < V → 0 < K → 0 < alpha → 0 ≤ S →
      ∃ M : QSSA.Mechanism,
        M.Vmax = V / alpha ∧ M.Km = K / alpha ∧
          QSSA.Mechanism.qssaRate M S = UNCOMP.uncompetitiveRate V K S alpha
  /-- 显式表观参数桥可实现性。
  Explicit apparent-parameter bridge realisation. -/
  apparent_match_realization :
    ∀ (V K S alpha : ℝ), 0 < V → 0 < K → 0 < alpha → 0 ≤ S →
      ∃ (M : QSSA.Mechanism) (b : ApparentParameterMatch M),
        b.V = V ∧ b.K = K ∧ b.alpha = alpha ∧
          QSSA.Mechanism.qssaRate M S = UNCOMP.uncompetitiveRate V K S alpha
  /-- `α > 1` 时严格可区分：反竞争速率严格低于 QSSA 速率。
  Strict distinguishability for `α > 1`: the uncompetitive rate is strictly
  below the QSSA rate. -/
  strict_distinguishability :
    ∀ (M : QSSA.Mechanism) {S alpha : ℝ}, 0 < S → 1 < alpha →
      UNCOMP.uncompetitiveRate M.Vmax M.Km S alpha < QSSA.Mechanism.qssaRate M S
  /-- 快速平衡零抑制剂特化：`I = 0` 且共享 `V_max`、`K_m` 时机理速率等于 QSSA 速率。
  Rapid-equilibrium zero-inhibitor specialization: for `I = 0` and shared
  `V_max`, `K_m`, the mechanism rate equals the QSSA rate. -/
  rapidEquilibrium_zero_inhibitor :
    ∀ (Mr : UNCOMP.RapidEquilibrium) (Mq : QSSA.Mechanism), Mr.I = 0 →
      Mr.Vmax = Mq.Vmax → Mr.Ks = Mq.Km →
      ∀ S : ℝ, 0 ≤ S → Mr.rate S = QSSA.Mechanism.qssaRate Mq S

/-- **Primary result.**  `ResultStatement` holds.

**主结果。** `ResultStatement` 成立。 -/
theorem Result : ResultStatement where
  uninhibited_equivalence := uninhibited_equivalence
  apparent_reparametrization := apparent_reparametrization
  qssa_representation := qssa_representation
  apparent_match_realization := apparent_match_realization
  strict_distinguishability := fun M {S alpha} hS hα =>
    strict_distinguishability (S := S) (alpha := alpha) M hS hα
  rapidEquilibrium_zero_inhibitor := rapidEquilibrium_zero_inhibitor

/-- Boundary/exclusion lemma: the uninhibited equivalence cannot be extended to
`α > 1`; there the two rate laws are strictly ordered.

边界/排除引理：未抑制等价不能延拓到 `α > 1`；该区域两条速率律严格有序。 -/
theorem equivalence_boundary (M : QSSA.Mechanism) {S alpha : ℝ}
    (hS : 0 < S) (hα : 1 < alpha) :
    UNCOMP.uncompetitiveRate M.Vmax M.Km S alpha < QSSA.Mechanism.qssaRate M S ∧
      UNCOMP.uncompetitiveRate M.Vmax M.Km S alpha ≠ QSSA.Mechanism.qssaRate M S :=
  ⟨strict_distinguishability M hS hα, not_uninhibited_for_inhibited M hS hα⟩

/-! ## Concrete nonempty witnesses -/

/-- Witness 1 (uninhibited equivalence).  The accepted QSSA example mechanism
`k₁ = 1`, `k₋₁ = 1`, `k₂ = 2`, `E_T = 1` has `K_m = 3`, `V_max = 2`; at
`S = 6` its rate equals the uncompetitive rate with `(V,K,α) = (2,3,1)`.

见证 1（未抑制等价）：已接受 QSSA 示例机理 `k₁=1`、`k₋₁=1`、`k₂=2`、`E_T=1`
有 `K_m=3`、`V_max=2`；在 `S=6` 处其速率等于 `(V,K,α)=(2,3,1)` 的反竞争速率。 -/
theorem witness_uninhibited :
    QSSA.Mechanism.qssaRate QSSA.Examples.exampleMechanism 6 =
      UNCOMP.uncompetitiveRate 2 3 6 1 := by
  let b : UninhibitedMatch QSSA.Examples.exampleMechanism :=
    { V := 2
      K := 3
      alpha := 1
      V_eq := QSSA.Examples.exampleMechanism_Vmax.symm
      K_eq := QSSA.Examples.exampleMechanism_Km.symm
      alpha_eq := rfl
      V_pos := by norm_num
      K_pos := by norm_num
      alpha_pos := by norm_num }
  simpa [b] using
    (uninhibited_equivalence QSSA.Examples.exampleMechanism b 6 (by norm_num))

/-- Witness 2 (concrete numerical value).  The uncompetitive rate at
`V = 12`, `K = 2`, `S = 6`, `α = 4` is `36/13`.

见证 2（具体数值）：`V=12`、`K=2`、`S=6`、`α=4` 时反竞争速率为 `36/13`。 -/
theorem witness_inhibited_value :
    UNCOMP.uncompetitiveRate 12 2 6 4 = 36 / 13 := by
  norm_num [UNCOMP.uncompetitiveRate]

/-- Witness 3 (QSSA representation).  The uncompetitive instance
`(V,K,α) = (12,2,4)` at `S = 6` is realised by a formal QSSA mechanism with
`V_max = 3` and `K_m = 1/2`.

见证 3（QSSA 表示）：反竞争实例 `(V,K,α)=(12,2,4)` 在 `S=6` 处由某个形式化
QSSA 机理实现，其 `V_max=3`、`K_m=1/2`。 -/
theorem witness_representation :
    ∃ M : QSSA.Mechanism,
      M.Vmax = 12 / 4 ∧ M.Km = 2 / 4 ∧
        QSSA.Mechanism.qssaRate M 6 = UNCOMP.uncompetitiveRate 12 2 6 4 :=
  qssa_representation 12 2 6 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Witness 4 (strict separation).  At the accepted QSSA example mechanism
(`V_max = 2`, `K_m = 3`) and `S = 6`, the inhibited rate with `α = 4` is
strictly below the QSSA rate.

见证 4（严格分离）：在已接受 QSSA 示例机理（`V_max=2`、`K_m=3`）与 `S=6` 处，
`α=4` 的抑制速率严格低于 QSSA 速率。 -/
theorem witness_inhibited_strict :
    UNCOMP.uncompetitiveRate 2 3 6 4 <
      QSSA.Mechanism.qssaRate QSSA.Examples.exampleMechanism 6 := by
  have h := strict_distinguishability QSSA.Examples.exampleMechanism
    (S := 6) (alpha := 4) (by norm_num) (by norm_num)
  simpa [QSSA.Examples.exampleMechanism_Vmax,
    QSSA.Examples.exampleMechanism_Km] using h

end ChemRelation
