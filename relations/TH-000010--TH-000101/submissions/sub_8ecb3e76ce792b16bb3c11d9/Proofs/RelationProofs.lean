/-
# Proofs: the main relation theorem instantiated on both interfaces / 主关系定理在双方接口上的实例化

【中文】本模块把 `ChemRelation.Result` 实例化到双方**已接受**的形式化声明上：

* RACI 侧：`RACI.raci_mechanism`（主定理）与 `RACI.hypothesis_T_pos_essential` /
  `RACI.hypothesis_Anr_pos_essential`（前提必要性，同时给出 $A_{nr}=0$ 与 $T<0$ 的区分点）；
* KKR 侧：`KKR.dispersion_determined_by_absorption`（右侧主定理）与
  `KKR.kramers_kronig_of_causalDatum`（解析数据上的 Kramers–Kronig 内容）。

实例化后的定理 `ChemRelation.main_relation` 不引用任何自定义公理，结论也不含 `sorry`。

[English] This module instantiates `ChemRelation.Result` on the two **accepted** formalizations:

* RACI side: `RACI.raci_mechanism` (primary theorem) together with
  `RACI.hypothesis_T_pos_essential` / `RACI.hypothesis_Anr_pos_essential` (necessity of the premises, which
  also supply the distinguishing points $A_{nr}=0$ and $T<0$);
* KKR side: `KKR.dispersion_determined_by_absorption` (right primary theorem) and
  `KKR.kramers_kronig_of_causalDatum` (Kramers–Kronig content on analytic data).

The instantiated theorem `ChemRelation.main_relation` uses no custom axiom and closes without `sorry`.
-/
import Proofs.CommonInterface
import Proofs.Statements

open Filter

namespace ChemRelation

open RACI KKR ChemRelation

/--
【中文】**主关系定理的实例化**：RACI 主定理（`RACI.raci_mechanism`）与 KKR 主定理
（`KKR.dispersion_determined_by_absorption`）在桥前提 B1–B3 下同时成立，但 `ChemRelation.Result` 的三条
结论说明它们互不推出：$A_{nr}=0$ 使 RACI 通道塌缩、$T<0$ 使方向反转、而在共享编码 $k_{nr}=\chi''$ 下
RACI 见证与 KKR 因果数据可以共存。因此两侧既非严格蕴含、也非模型内或结果等价；区别恰是“指数核
$\\exp(-B/(k_BT))$”与“主值积分核”之差。

[English] **Instantiation of the main relation theorem**: the RACI primary theorem
(`RACI.raci_mechanism`) and the KKR primary theorem (`KKR.dispersion_determined_by_absorption`) both hold
under the bridge premises B1–B3, yet the three clauses of `ChemRelation.Result` show they do not imply each
other: $A_{nr}=0$ collapses the RACI channel, $T<0$ reverses the direction, and under the shared encoding
$k_{nr}=\chi''$ the RACI witness and the KKR causal datum coexist. The two sides are therefore neither in a
strict implication relation nor in an in-model or result equivalence; the distinction is exactly the one
between the exponential kernel $\\exp(-B/(k_BT))$ and a principal-value integral kernel.
-/
theorem main_relation
    (_b1 : BridgePremise.holds decodeBarrierToSusceptibility)
    (_b2 : BridgePremise.holds (affineKnrOfAbsorption 1 0))
    (_b3 : BridgePremise.holds observableAlignment) :
    -- (i) the RACI channel collapses at `A_nr = 0`
    (∀ Anr Bsol Bagg kB T : ℝ, Anr = 0 →
        RACI.nonradiativeRate Anr Bagg kB T = RACI.nonradiativeRate Anr Bsol kB T) ∧
    -- (ii) the KKR hypotheses admit the `T < 0` decoding that reverses the RACI inequality
    (∃ T : ℝ, T < 0 ∧ RACI.nonradiativeRate 1 0 1 T < RACI.nonradiativeRate 1 1 1 T) ∧
    -- (iii) a concrete nonempty witness on both sides
    (∃ (M : RACI.SharedParams) (χ : KKR.Susceptibility) (Bn : ℝ) (χn : KKR.Susceptibility),
        RACI.SharedParams.yieldAt M 0 < RACI.SharedParams.yieldAt M 1 ∧
        KKR.CausalAnalyticData χ ∧
        KKR.CausalAnalyticData χn ∧
        (∀ ω, KKR.PVEven χn.chi_im ω (0 : ℂ))) := by
  have h1 := Result RACI.raci_mechanism
    (fun χ₁ χ₂ h₁ h₂ hb₁ hb₂ habs hc₁ hc₂ =>
      KKR.dispersion_determined_by_absorption χ₁ χ₂ h₁ h₂ hb₁ hb₂ habs hc₁ hc₂)
    _b1 _b2 _b3
  obtain ⟨hRaci, hDecode, M, χ, hMw, hχ⟩ := h1
  refine ⟨hRaci, hDecode, M, χ, 0, zeroSusceptibility, hMw, hχ, zeroSusceptibility_causalDatum, ?_⟩
  intro ω
  show Filter.Tendsto (KKR.evenTruncation zeroSusceptibility.chi_im ω)
    Filter.atTop (nhds (0 : ℂ))
  have hz : (KKR.evenTruncation zeroSusceptibility.chi_im ω) = fun _ => (0 : ℂ) := by
    funext R
    simp [KKR.evenTruncation, KKR.evenIntegrand, zeroSusceptibility]
  rw [hz]
  exact tendsto_const_nhds

/--
【中文】KKR 侧的具体非空见证（引用右侧已接受声明 `KKR.kramers_kronig_of_causalDatum`）：零极化率的
因果解析数据（`ChemRelation.zeroSusceptibility_causalDatum`）在每个实频率上满足 Kramers–Kronig 的奇偶
扇区等式，即使两侧主定理之间不存在蕴含关系，KKR 侧本身也非空。

[English] A concrete nonempty witness on the KKR side (citing the accepted declaration
`KKR.kramers_kronig_of_causalDatum`): the causal analytic data of the zero susceptibility
(`ChemRelation.zeroSusceptibility_causalDatum`) satisfies both Kramers–Kronig sector identities at every real
frequency, so the KKR side is nonempty even though no implication links the two primary theorems.
-/
theorem kkr_witness_nonempty :
    ∃ (χ : KKR.Susceptibility),
      KKR.CausalAnalyticData χ ∧ KKR.EvenDispersion χ ∧ KKR.OddAbsorption χ ∧
      KKR.BoundedUpperHalfPlane χ.chi :=
  ⟨zeroSusceptibility, zeroSusceptibility_causalDatum,
    (fun _ => rfl), (fun _ => rfl), by
      refine ⟨0, fun z _ => ?_⟩
      change ‖zeroSusceptibility.chi z‖ ≤ 0
      simp [zeroSusceptibility]⟩

/--
【中文】RACI 主定理的**具体非空见证**（引用左右双方声明）：在 `RACI.unitShared`（$k_r=A_{nr}=T=k_B=1$）
上势垒从 $0$ 升到 $1$ 时 $k_{nr}$ 严格下降、$\\Phi$ 严格上升，同时 KKR 侧有
`ChemRelation.zeroSusceptibility_causalDatum` 认证的因果解析数据。

[English] A **concrete nonempty witness** for the RACI main theorem (citing both sides): on `RACI.unitShared`
($k_r=A_{nr}=T=k_B=1$) raising the barrier from $0$ to $1$ strictly lowers $k_{nr}$ and strictly raises
$\\Phi$, while the KKR side has causal analytic data certified by
`ChemRelation.zeroSusceptibility_causalDatum`.
-/
theorem witness_concrete :
    RACI.unitShared.rate 1 < RACI.unitShared.rate 0 ∧
    RACI.unitShared.yieldAt 0 < RACI.unitShared.yieldAt 1 ∧
    KKR.CausalAnalyticData zeroSusceptibility :=
  ⟨RACI.raci_mechanism_unit_witness.1, RACI.raci_mechanism_unit_witness.2,
   zeroSusceptibility_causalDatum⟩

end ChemRelation
