/-
  ChemRelation — proof module for the `resultEquivalence` exploration
  between TH-000020 (QSSA) and TH-000022 (Uncompetitive Inhibition).

  Main ingredients:

  * `uninhibited_equivalence`: on bridge B2 (`V = V_max`, `K = K_m`,
    `α = 1`) the uncompetitive rate equals the QSSA rate for every
    mechanism and every `S ≥ 0`;
  * `apparent_reparametrization`: for `α ≠ 0`, the uncompetitive law is
    the Michaelis–Menten law with apparent parameters `V/α`, `K/α`;
  * `qssa_representation`: every uncompetitive rate with positive
    parameters is realised by a formal QSSA mechanism (bridge B3);
  * `strict_distinguishability`: for `α > 1` the two rates are strictly
    ordered at every `S > 0`, so the equivalence has a sharp boundary;
  * `rapidEquilibrium_zero_inhibitor`: at `I = 0` the accepted
    rapid-equilibrium mechanism rate equals the QSSA rate.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Definitions

namespace ChemRelation

open ChemLean.Kernel

/-- Bridge B1/B2 (uninhibited equivalence).  For every accepted QSSA
mechanism `M`, every `S ≥ 0` and every right-hand parameter triple matching
`V = V_max`, `K = K_m`, `α = 1`, the uncompetitive rate equals the QSSA rate.

桥 B1/B2（未抑制等价）：对任意已接受 QSSA 机理 `M`、任意 `S ≥ 0`，以及满足
`V = V_max`、`K = K_m`、`α = 1` 的右端参数三元组，反竞争速率等于 QSSA 速率。 -/
theorem uninhibited_equivalence (M : QSSA.Mechanism) (b : UninhibitedMatch M)
    (S : ℝ) (hS : 0 ≤ S) :
    QSSA.Mechanism.qssaRate M S = UNCOMP.uncompetitiveRate b.V b.K S b.alpha := by
  rw [QSSA.Mechanism.qssa_rate_eq_mmRate M S hS]
  rw [b.V_eq, b.K_eq, b.alpha_eq]
  simp [QSSA.Mechanism.mmRate, UNCOMP.uncompetitiveRate]

/-- Bridge B3 (apparent-parameter reparametrization).  For `α ≠ 0`, the
uncompetitive law is exactly the Michaelis–Menten closed form with apparent
maximum velocity `V/α` and apparent Michaelis constant `K/α`.

桥 B3（表观参数重参数化）：当 `α ≠ 0` 时，反竞争速率律恰为以 `V/α` 为表观
最大速率、`K/α` 为表观 Michaelis 常数的米氏闭式。 -/
theorem apparent_reparametrization (V K S alpha : ℝ) (hα : alpha ≠ 0) :
    UNCOMP.uncompetitiveRate V K S alpha = (V / alpha) * S / (K / alpha + S) := by
  rw [UNCOMP.uncompetitiveRate_eq_mmRate V K S alpha hα]
  simp [UNCOMP.mmRate, UNCOMP.apparentVmax, UNCOMP.apparentKm]

/-- The formal mechanism `mechanismOf` has maximal rate `V/α`.

形式化机理 `mechanismOf` 的最大速率为 `V/α`。 -/
theorem mechanismOf_Vmax (V K alpha : ℝ) (hV : 0 < V) (hK : 0 < K)
    (hα : 0 < alpha) :
    (mechanismOf V K alpha hV hK hα).Vmax = V / alpha := by
  unfold mechanismOf QSSA.Mechanism.Vmax
  ring

/-- The formal mechanism `mechanismOf` has Michaelis constant `K/α`.

形式化机理 `mechanismOf` 的 Michaelis 常数为 `K/α`。 -/
theorem mechanismOf_Km (V K alpha : ℝ) (hV : 0 < V) (hK : 0 < K)
    (hα : 0 < alpha) :
    (mechanismOf V K alpha hV hK hα).Km = K / alpha := by
  unfold mechanismOf QSSA.Mechanism.Km
  field_simp [ne_of_gt hK, ne_of_gt hα]
  ring

/-- Bridge B3, forward direction: every uncompetitive rate with positive
parameters is the QSSA rate of a formal mechanism whose `V_max`, `K_m` are
the apparent parameters `V/α`, `K/α`.  This is an existence statement over
the QSSA model class, not a physical realisation claim.

桥 B3 正向：任意正参数反竞争速率都是某个形式化 QSSA 机理的 QSSA 速率，该机理
的 `V_max`、`K_m` 为表观参数 `V/α`、`K/α`。这是 QSSA 模型类上的存在性陈述，
不是物理实现声明。 -/
theorem qssa_representation (V K S alpha : ℝ) (hV : 0 < V) (hK : 0 < K)
    (hα : 0 < alpha) (hS : 0 ≤ S) :
    ∃ M : QSSA.Mechanism,
      M.Vmax = V / alpha ∧ M.Km = K / alpha ∧
        QSSA.Mechanism.qssaRate M S = UNCOMP.uncompetitiveRate V K S alpha := by
  refine ⟨mechanismOf V K alpha hV hK hα,
    mechanismOf_Vmax V K alpha hV hK hα,
    mechanismOf_Km V K alpha hV hK hα, ?_⟩
  rw [QSSA.Mechanism.qssa_rate_eq_mmRate _ S hS]
  unfold QSSA.Mechanism.mmRate
  rw [mechanismOf_Vmax V K alpha hV hK hα, mechanismOf_Km V K alpha hV hK hα]
  exact (apparent_reparametrization V K S alpha (ne_of_gt hα)).symm

/-- Bridge B3 as an explicit `ApparentParameterMatch`: every positive
uncompetitive parameter triple is matched by a formal QSSA mechanism.

桥 B3 的显式 `ApparentParameterMatch` 形式：任意正反竞争参数三元组都可被某个
形式化 QSSA 机理匹配。 -/
theorem apparent_match_realization (V K S alpha : ℝ) (hV : 0 < V) (hK : 0 < K)
    (hα : 0 < alpha) (hS : 0 ≤ S) :
    ∃ (M : QSSA.Mechanism) (b : ApparentParameterMatch M),
      b.V = V ∧ b.K = K ∧ b.alpha = alpha ∧
        QSSA.Mechanism.qssaRate M S = UNCOMP.uncompetitiveRate V K S alpha := by
  let M : QSSA.Mechanism := mechanismOf V K alpha hV hK hα
  let b : ApparentParameterMatch M :=
    { V := V
      K := K
      alpha := alpha
      alpha_pos := hα
      Vmax_eq := mechanismOf_Vmax V K alpha hV hK hα
      Km_eq := mechanismOf_Km V K alpha hV hK hα }
  refine ⟨M, b, rfl, rfl, rfl, ?_⟩
  · rw [QSSA.Mechanism.qssa_rate_eq_mmRate _ S hS]
    unfold QSSA.Mechanism.mmRate
    rw [mechanismOf_Vmax V K alpha hV hK hα, mechanismOf_Km V K alpha hV hK hα]
    exact (apparent_reparametrization V K S alpha (ne_of_gt hα)).symm

/-- The equivalence has a sharp boundary: for `α > 1` and `S > 0` the
uncompetitive rate is strictly below the QSSA rate at the same `V_max`, `K_m`.
This is the formal statement that the two theories are distinguishable once
the uninhibited matching `α = 1` fails.

等价关系有明确边界：当 `α > 1`、`S > 0` 时，反竞争速率在相同 `V_max`、`K_m`
下严格低于 QSSA 速率。这是“一旦未抑制匹配 `α = 1` 失效，两理论可区分”的
形式陈述。 -/
theorem strict_distinguishability (M : QSSA.Mechanism) {S alpha : ℝ}
    (hS : 0 < S) (hα : 1 < alpha) :
    UNCOMP.uncompetitiveRate M.Vmax M.Km S alpha < QSSA.Mechanism.qssaRate M S := by
  have h := UNCOMP.uncompetitiveRate_lt_mmRate M.Vmax_pos M.Km_pos hS hα
  rw [QSSA.Mechanism.qssa_rate_eq_mmRate M S (le_of_lt hS)]
  simpa [QSSA.Mechanism.mmRate, UNCOMP.mmRate] using h

/-- At zero inhibitor the accepted rapid-equilibrium uncompetitive factor is
`α = 1`.

零抑制剂时，已接受快速平衡模型的反竞争因子为 `α = 1`。 -/
theorem alpha_eq_one_of_I_eq_zero (M : UNCOMP.RapidEquilibrium) (hI : M.I = 0) :
    M.alpha = 1 := by
  unfold UNCOMP.RapidEquilibrium.alpha
  rw [hI]
  simp

/-- Mechanism-level bridge: if the accepted rapid-equilibrium uncompetitive
mechanism has zero inhibitor and shares `V_max`, `K_m` with a QSSA mechanism,
then its product-formation rate equals the QSSA rate at every `S ≥ 0`.

机理级桥：若已接受快速平衡反竞争模型的抑制剂浓度为零，且与某 QSSA 机理共享
`V_max`、`K_m`，则其产物生成速率在任意 `S ≥ 0` 处等于 QSSA 速率。 -/
theorem rapidEquilibrium_zero_inhibitor (Mr : UNCOMP.RapidEquilibrium)
    (Mq : QSSA.Mechanism) (hI : Mr.I = 0) (hV : Mr.Vmax = Mq.Vmax)
    (hK : Mr.Ks = Mq.Km) (S : ℝ) (hS : 0 ≤ S) :
    Mr.rate S = QSSA.Mechanism.qssaRate Mq S := by
  rw [Mr.rate_eq_uncompetitiveRate S hS, alpha_eq_one_of_I_eq_zero Mr hI]
  let b : UninhibitedMatch Mq :=
    { V := Mr.Vmax
      K := Mr.Ks
      alpha := 1
      V_eq := hV
      K_eq := hK
      alpha_eq := rfl
      V_pos := Mr.Vmax_pos
      K_pos := Mr.Ks_pos
      alpha_pos := one_pos }
  simpa [b] using (uninhibited_equivalence Mq b S hS).symm

/-- Exclusion form of the boundary: for `α > 1` and `S > 0` the uncompetitive
rate is not equal to the QSSA rate.

边界的排除形式：当 `α > 1`、`S > 0` 时，反竞争速率不等于 QSSA 速率。 -/
theorem not_uninhibited_for_inhibited (M : QSSA.Mechanism) {S alpha : ℝ}
    (hS : 0 < S) (hα : 1 < alpha) :
    UNCOMP.uncompetitiveRate M.Vmax M.Km S alpha ≠ QSSA.Mechanism.qssaRate M S :=
  ne_of_lt (strict_distinguishability M hS hα)

end ChemRelation
