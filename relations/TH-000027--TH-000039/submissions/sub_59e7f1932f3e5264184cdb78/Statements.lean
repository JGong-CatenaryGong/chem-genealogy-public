/-
  ChemRelation — main comparison statements between

  * TH-000027 "荧光与磷光" (Fluorescence-Phosphorescence), card-level result
    `FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield`:
    $\Phi_P/\Phi_F=(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$, independent of $k_{IC}$, and
  * TH-000039 "Stokes 位移" (Stokes Shift), card-level result
    `StokesShift.stokes_shift_eq_two_lambda`: $\Delta E=2\lambda$, independent
    of $e_{00}$,

  under the explicit formal encoding bridge `ChemRelation.RatioShiftBridge`.

  ## What is and is not claimed

  The two accepted theories describe different quantities in different models
  (a dimensionless yield ratio in a kinetic branching scheme versus an energy
  shift in a two-surface model).  There is no literal card-level map from the
  five rate constants to $(\lambda,e_{00})$.  What *is* proved here is:

  * both card-level results are instances of one algebraic principle: a common
    one-parameter perturbation cancels from a ratio (multiplicative case) or
    from a difference (additive case), and the two cases are related by
    `Real.log` (`ChemRelation.SharedCancellationPattern`);
  * under the encoding bridge $\lambda=\frac12\Phi_P/\Phi_F$
    (`ChemRelation.RatioShiftBridge`), the right Stokes shift equals the left
    yield ratio for every $e_{00}$ and every admissible $k_{IC}$
    (`ChemRelation.Result`);
  * the bridge value is unique and is not optional: no curvature depending only
    on the S₁ data or only on the T₁ data can reproduce the ratio, and the naive
    S₁-only choice $\lambda=k_{ISC}/(2k_F)$ fails whenever $k_{NR}>0$
    (`ChemRelation.no_universal_implication`);
  * the match concerns the invariants only; the companion observables
    $(\Phi_F,\Phi_P)$ and $(E_{abs},E_{em})$ vary with their nuisance
    parameters and are not matched.

  The encoding is a formal comparison device; no physical identification of a
  reorganisation energy with a yield ratio, and no claim about real molecules,
  is made.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs
import Mathlib.Tactic.NormNum

namespace ChemRelation

/-- 共享抵消原理（中文）：(i) 加法形式——两数同时平移，其差不变；
(ii) 乘法形式——两数同时缩放，其商不变；(iii) 乘法形式是加法形式沿
`Real.log` 的像。左端卡片使用 (ii)（共同分母 $k_F+k_{ISC}+k_{IC}$ 从产率比中消去），
右端卡片使用 (i)（共同偏移 $e_{00}$ 从 Stokes 位移中消去）。本关系认证的“数学巧合”
就是这两条结果分别是同一抵消原理的乘法与加法实例。

The shared cancellation principle: (i) the additive form — translating two
numbers leaves their difference unchanged; (ii) the multiplicative form —
scaling two numbers leaves their quotient unchanged; (iii) the multiplicative
form is the additive form transported along `Real.log`.  The left card uses
(ii) (the common denominator $k_F+k_{ISC}+k_{IC}$ cancels from the yield ratio)
and the right card uses (i) (the common offset $e_{00}$ cancels from the Stokes
shift).  The mathematical coincidence certified here is exactly that the two
results are the multiplicative and additive instances of this one principle. -/
theorem SharedCancellationPattern :
    (∀ u v δ : ℝ, (u + δ) - (v + δ) = u - v) ∧
      (∀ x y g : ℝ, 0 < g → (g * x) / (g * y) = x / y) ∧
      (∀ x y g : ℝ, 0 < x → 0 < y → 0 < g →
        Real.log (g * x) - Real.log (g * y) = Real.log x - Real.log y) := by
  refine ⟨additive_common_shift, ?_, ?_⟩
  · intro x y g hg
    exact multiplicative_common_scale x y g (ne_of_gt hg)
  · intro x y g hx hy hg
    exact log_common_scale x y g hx hy hg

/-- **主声明 `ChemRelation.Result`**（中文）：对任意左端能级方案 `L`、任意 $e_{00}$
与任意显式桥 `B`，
(1) 右端卡片的主恒等式成立：$\Delta E=2\lambda$；
(2) 桥值等于左端形式编码值 `bridgeLam L`；
(3) 右端 Stokes 位移等于左端产率比（桥下一致性）；
(4) 该一致性对任意 $e_{00}'$ 成立（右端 `e00` 独立性）；
(5) 该一致性对任意可接受的 $k_{IC}'$ 成立（左端 `kIC` 独立性）；
(6) 使右端位移等于左端不变量的 $\lambda$ 恰为 `bridgeLam L`（唯一性）；
(7) 吸收能与发射能分别是 $\lambda+e_{00}$ 与 $e_{00}-\lambda$。
所有桥前提作为 `B` 的字段显式保留。

**Main declaration `ChemRelation.Result`.** For every left level scheme `L`,
every `e00` and every explicit bridge `B`:
(1) the right card's main identity holds: $\Delta E=2\lambda$;
(2) the bridge value equals the left encoding value `bridgeLam L`;
(3) the right Stokes shift equals the left yield ratio (bridge agreement);
(4) the agreement holds for every $e_{00}'$ (right `e00`-independence);
(5) the agreement holds for every admissible $k_{IC}'$ (left `kIC`-independence);
(6) the curvature making the right shift equal the left invariant is exactly
`bridgeLam L` (uniqueness);
(7) absorption and emission energies are $\lambda+e_{00}$ and $e_{00}-\lambda$.
Every bridge premise is kept as an explicit field of `B`. -/
theorem Result (L : FluorPhos.LevelScheme) (e00 : ℝ) (B : RatioShiftBridge L) :
    (StokesShift.stokesShift B.lam e00 = 2 * B.lam) ∧
      (B.lam = bridgeLam L) ∧
      (rightInvariant B.lam e00 = leftInvariant L) ∧
      (∀ e00' : ℝ, rightInvariant B.lam e00' = rightInvariant B.lam e00) ∧
      (∀ (kIC' : ℝ) (hkIC' : 0 ≤ kIC') (hS1 : 0 < L.kF + L.kISC + kIC'),
        leftInvariant (withIC L kIC' hkIC' hS1) = leftInvariant L) ∧
      (∀ lam' : ℝ, rightInvariant lam' e00 = leftInvariant L ↔ lam' = bridgeLam L) ∧
      (StokesShift.absorptionEnergy B.lam e00 = B.lam + e00) ∧
      (StokesShift.emissionEnergy B.lam e00 = e00 - B.lam) :=
  ⟨StokesShift.stokes_shift_eq_two_lambda B.lam e00,
    B.lam_eq,
    bridge_agreement L e00 B,
    fun e00' => rightInvariant_independent_of_e00 B.lam e00' e00,
    fun kIC' hkIC' hS1 => withIC_ratio L kIC' hkIC' hS1,
    fun lam' => bridgeLam_unique L e00 lam',
    StokesShift.absorptionEnergy_eq B.lam e00,
    StokesShift.emissionEnergy_eq B.lam e00⟩

/-- **桥前提的必要性 / 无普遍蕴含**（中文）：桥不是可省略的装饰。
(i) 不存在只依赖左端 S₁ 数据 $(k_F,k_{ISC},k_{IC})$ 的曲率规则，能对所有能级方案
复现产率比；(ii) 不存在只依赖左端 T₁ 数据 $(k_P,k_{NR})$ 的曲率规则，能对所有能级
方案复现产率比；(iii) 对任意常数 $c$，$\lambda=c\,(k_{ISC}/k_F)$ 失效；
(iv) 对任意常数 $c$，$\lambda=c\,(k_P/(k_P+k_{NR}))$ 失效。因此右端单参数
$\lambda$ 必须同时编码 S₁ 速率比与 T₁ 分支因子；“把 $\lambda$ 等同于某个单一速率
或某个单侧因子”的朴素桥必然在某些参数处失效
（`ChemRelation.naive_s1_bridge_fails` 给出具体失败值）。

**Bridge-premise necessity / no universal implication.** The bridge is not
dispensable decoration.  (i) No curvature rule depending only on the left S₁
data $(k_F,k_{ISC},k_{IC})$ can reproduce the yield ratio for all level schemes;
(ii) no curvature rule depending only on the left T₁ data $(k_P,k_{NR})$ can do
so either; (iii) for every constant $c$, $\lambda=c\,(k_{ISC}/k_F)$ fails;
(iv) for every constant $c$, $\lambda=c\,(k_P/(k_P+k_{NR}))$ fails.  Hence the
right single parameter $\lambda$ must encode both the S₁ rate ratio and the T₁
branching factor; a naive bridge identifying $\lambda$ with a single rate or a
single-sided factor necessarily fails at some parameters
(`ChemRelation.naive_s1_bridge_fails` gives a concrete failing value). -/
theorem no_universal_implication :
    (∀ f : ℝ → ℝ → ℝ → ℝ, ∃ L : FluorPhos.LevelScheme,
        rightInvariant (f L.kF L.kISC L.kIC) 0 ≠ leftInvariant L) ∧
      (∀ f : ℝ → ℝ → ℝ, ∃ L : FluorPhos.LevelScheme,
        rightInvariant (f L.kP L.kNR) 0 ≠ leftInvariant L) ∧
      (∀ c : ℝ, ∃ L : FluorPhos.LevelScheme,
        rightInvariant (c * (L.kISC / L.kF)) 0 ≠ leftInvariant L) ∧
      (∀ c : ℝ, ∃ L : FluorPhos.LevelScheme,
        rightInvariant (c * (L.kP / (L.kP + L.kNR))) 0 ≠ leftInvariant L) :=
  ⟨no_s1_only_bridge, no_t1_only_bridge, no_constant_s1_rate_bridge,
    no_constant_t1_branch_bridge⟩

/-! ## Concrete non-empty witnesses / 具体非空见证 -/

namespace Examples

/-- 见证桥（中文）：S1B 的规范编码桥，桥值 $\lambda=1/4$。
    Witness bridge: the canonical encoding bridge of S1B, with
    $\lambda=1/4$. -/
noncomputable def bridgeS1B : RatioShiftBridge schemeS1B :=
  canonicalBridge schemeS1B (by norm_num [schemeS1B]) (by norm_num [schemeS1B])

/-- 左端见证值（中文）：`leftInvariant schemeS1B = 1/2`。
    Left witness value: `leftInvariant schemeS1B = 1/2`. -/
theorem witness_leftInvariant : leftInvariant schemeS1B = 1 / 2 := by
  rw [leftInvariant_eq]
  norm_num [schemeS1B]

/-- 桥值见证（中文）：`bridgeS1B.lam = 1/4`。
    Bridge-value witness: `bridgeS1B.lam = 1/4`. -/
theorem witness_bridgeLam : bridgeS1B.lam = 1 / 4 := by
  have h : bridgeS1B.lam = bridgeLam schemeS1B := rfl
  rw [h]
  unfold bridgeLam
  norm_num [schemeS1B]

/-- 右端见证值（中文）：`rightInvariant bridgeS1B.lam 0 = 1/2`。
    Right witness value: `rightInvariant bridgeS1B.lam 0 = 1/2`. -/
theorem witness_rightInvariant : rightInvariant bridgeS1B.lam 0 = 1 / 2 := by
  rw [rightInvariant_eq_two_lam, witness_bridgeLam]
  norm_num

/-- 桥下一致性见证（中文）：两个不变量在具体参数处相等，且都等于 `1/2`。
    Bridge-agreement witness: the two invariants agree at concrete parameters
    and both equal `1/2`. -/
theorem witness_agreement :
    rightInvariant bridgeS1B.lam 0 = leftInvariant schemeS1B ∧
      rightInvariant bridgeS1B.lam 0 = 1 / 2 ∧
      leftInvariant schemeS1B = 1 / 2 :=
  ⟨bridge_agreement schemeS1B 0 bridgeS1B, witness_rightInvariant,
    witness_leftInvariant⟩

/-- `e00` 不变性见证（中文）：桥值固定时，$e_{00}=0$ 与 $e_{00}=7$ 给出同一不变量。
    `e00`-invariance witness: at fixed bridge value, `e00 = 0` and `e00 = 7`
    give the same invariant. -/
theorem witness_e00_invariance :
    rightInvariant bridgeS1B.lam 0 = rightInvariant bridgeS1B.lam 7 :=
  rightInvariant_independent_of_e00 bridgeS1B.lam 0 7

/-- 朴素 S₁ 单侧桥的失效见证（中文）：取 $\lambda=k_{ISC}/(2k_F)=1/2$ 时右端位移为
$1$，而左端产率比为 $1/2$；差值正是被忽略的 T₁ 分支因子 $1/2$。
    Failure witness for the naive S₁-only bridge: at
    $\lambda=k_{ISC}/(2k_F)=1/2$ the right shift is `1` while the left ratio is
    `1/2`; the difference is exactly the omitted T₁ branching factor `1/2`. -/
theorem witness_naive_s1_fails :
    rightInvariant (schemeS1B.kISC / (2 * schemeS1B.kF)) 0 = 1 ∧
      leftInvariant schemeS1B = 1 / 2 := by
  constructor
  · rw [rightInvariant_eq_two_lam]
    norm_num [schemeS1B]
  · exact witness_leftInvariant

/-- 个体产率随 `kIC` 变化的见证（中文）：`schemeS1B` 与 `schemeIC1` 的产率比都为
`1/2`，但荧光产率分别为 `1/2` 与 `1/3`、磷光产率分别为 `1/4` 与 `1/6`。
    Witness that the individual yields vary with `kIC`: `schemeS1B` and
    `schemeIC1` both have ratio `1/2`, but fluorescence yields `1/2` and `1/3`
    and phosphorescence yields `1/4` and `1/6`. -/
theorem witness_ic_varies_yields :
    leftInvariant schemeS1B = leftInvariant schemeIC1 ∧
      schemeS1B.fluorescenceYield = 1 / 2 ∧
      schemeIC1.fluorescenceYield = 1 / 3 ∧
      schemeS1B.phosphorescenceYield = 1 / 4 ∧
      schemeIC1.phosphorescenceYield = 1 / 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [leftInvariant_eq, leftInvariant_eq]
    norm_num [schemeS1B, schemeIC1]
  · rw [FluorPhos.LevelScheme.fluorescenceYield_eq]
    norm_num [schemeS1B]
  · rw [FluorPhos.LevelScheme.fluorescenceYield_eq]
    norm_num [schemeIC1]
  · rw [FluorPhos.LevelScheme.phosphorescenceYield_eq]
    norm_num [schemeS1B]
  · rw [FluorPhos.LevelScheme.phosphorescenceYield_eq]
    norm_num [schemeIC1]

/-- `Result` 在见证桥上的实例化（中文）：主声明的全部子句在具体参数处成立。
    Instantiation of `Result` on the witness bridge: every clause of the main
    declaration holds at concrete parameters. -/
theorem witness_Result :
    (StokesShift.stokesShift bridgeS1B.lam 0 = 2 * bridgeS1B.lam) ∧
      (rightInvariant bridgeS1B.lam 0 = leftInvariant schemeS1B) ∧
      (rightInvariant bridgeS1B.lam 0 = 1 / 2) := by
  have h := Result schemeS1B 0 bridgeS1B
  exact ⟨h.1, h.2.2.1, witness_rightInvariant⟩

end Examples

end ChemRelation
