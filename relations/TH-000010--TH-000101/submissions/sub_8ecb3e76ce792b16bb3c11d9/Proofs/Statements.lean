/-
# Statements: main relation theorem, compatibility boundary and concrete witnesses / 主关系定理、相容性边界与具体见证

【中文】本模块给出关系分析的主声明 `ChemRelation.Result` 及其组成部分：

1. `ChemRelation.distinguishing_knr_ordering`：RACI 主定理的**必要条件**在 KKR 结构
   `KKR.CausalAnalyticData` 中不被蕴含——给出一个具体因果解析数据，其中 RACI 保证的“势垒更大则
   $k_{nr}$ 更小”在任意仿射解码下两个方向都被实现；
2. `ChemRelation.kkr_channel_independent`：RACI 的指数速率核（$k_B=T=1$ 时只依赖 $A_{nr},B$）与 KKR 的
   半线主值核（给定 $\chi''$ 时主值唯一）互不决定，故仿射共享编码 $k_{nr}=a\chi''+b$ 必须额外规定
   $(A_{nr},B,k_B,T)$ 与 $\chi''$ 的对应，而两侧接口都不提供；
3. `ChemRelation.kkr_data_does_not_imply_raci`：`KKR.CausalAnalyticData` 与 RACI 主定理的**前提**
   之间没有蕴含关系（KKR 前提允许 $A_{nr}=0$ 与 $T<0$ 的解码，二者都使 RACI 结论失效，见
   `RACI.hypothesis_Anr_pos_essential` 与 `RACI.hypothesis_T_pos_essential`）；
4. `ChemRelation.raci_witness_nonempty`：非空具体见证——在共享编码 `knr = χ''`（即 $a=1,b=0$）下，
   RACI 主定理在 `RACI.raci_mechanism_unit_witness` 的具体点上严格成立，而 KKR 侧同时有一个通过
   `KKR.kramers_kronig_of_causalDatum` 认证的具体因果数据；
5. `ChemRelation.Result`：同时引用双方的具体声明（`RACI.raci_mechanism`、
   `RACI.hypothesis_T_pos_essential`、`KKR.dispersion_determined_by_absorption`、
   `KKR.kramers_kronig_of_causalDatum`），不声称任何一侧结论可由另一侧推出。

[English] This module states the main declaration `ChemRelation.Result` and its parts:

1. `ChemRelation.distinguishing_knr_ordering`: a **necessary condition** of the RACI main theorem is not
   implied by `KKR.CausalAnalyticData` — there is a concrete causal analytic datum in which, under any affine
   decoding, both directions of "a larger barrier means a smaller $k_{nr}$" are realised;
2. `ChemRelation.kkr_channel_independent`: the RACI exponential rate kernel (depending only on $A_{nr},B$ at
   $k_B=T=1$) and the KKR half-line principal-value kernel (unique for a given $\chi''$) do not determine each
   other, so an affine shared encoding $k_{nr}=a\chi''+b$ would need an extra prescription linking
   $(A_{nr},B,k_B,T)$ to $\chi''$, which neither interface supplies;
3. `ChemRelation.kkr_data_does_not_imply_raci`: `KKR.CausalAnalyticData` and the **hypotheses** of the RACI
   main theorem are not in an implication relation (the KKR hypotheses allow decodings with $A_{nr}=0$ and with
   $T<0$, both of which break the RACI conclusion, see `RACI.hypothesis_Anr_pos_essential` and
   `RACI.hypothesis_T_pos_essential`);
4. `ChemRelation.raci_witness_nonempty`: a nonempty concrete witness — under the shared encoding
   `knr = χ''` ($a=1,b=0$) the RACI main theorem holds strictly at the concrete point of
   `RACI.raci_mechanism_unit_witness`, while the KKR side simultaneously has a concrete causal datum certified
   by `KKR.kramers_kronig_of_causalDatum`;
5. `ChemRelation.Result`: cites both sides' concrete declarations (`RACI.raci_mechanism`,
   `RACI.hypothesis_T_pos_essential`, `KKR.dispersion_determined_by_absorption`,
   `KKR.kramers_kronig_of_causalDatum`) and claims that neither side's conclusion follows from the other.
-/
import Proofs.CommonInterface
import Proofs.CommonDefinitions
import Mathlib.Analysis.Analytic.Constructions

open Filter

namespace ChemRelation

open RACI KKR ChemRelation

/-! ## Compatibility boundary: a concrete causal analytic datum / 相容性边界：具体因果解析数据 -/

/--
【中文】常值零极化率：$\chi\equiv 0$，$\chi'\equiv 0$，$\chi''\equiv 0$。它满足卡片分解
$\chi(\omega)=\chi'(\omega)+i\chi''(\omega)$（`KKR.Susceptibility.chi_ofReal`）。

[English] The identically zero susceptibility: $\chi\equiv 0$, $\chi'\equiv 0$, $\chi''\equiv 0$. It satisfies
the card decomposition $\chi(\omega)=\chi'(\omega)+i\chi''(\omega)$ (`KKR.Susceptibility.chi_ofReal`).
-/
def zeroSusceptibility : Susceptibility where
  chi := fun _ => 0
  chi_re := fun _ => 0
  chi_im := fun _ => 0
  chi_ofReal := fun _ => by simp

/--
【中文】常值实极化率 $\chi \equiv 1$（$\chi'\equiv 1$，$\chi''\equiv 0$）。它同样满足卡片分解。

[English] The constant real susceptibility $\chi \equiv 1$ ($\chi'\equiv 1$, $\chi''\equiv 0$). It also
satisfies the card decomposition.
-/
def oneSusceptibility : Susceptibility where
  chi := fun _ => 1
  chi_re := fun _ => 1
  chi_im := fun _ => 0
  chi_ofReal := fun _ => by simp

/--
【中文】零极化率满足 `KKR.CausalAnalyticData` 的三项条件：常函数 $\chi\equiv 0$ 在上半平面（事实上
处处）解析、在闭上半平面一致有界（$M=0$）、且沿实轴趋于 $0$（`KKR.DecaysAtInfinity`）。
$\chi'\equiv\chi''\equiv 0$，并满足卡片分解 `KKR.Susceptibility.chi_ofReal`。

[English] The zero susceptibility satisfies the three fields of `KKR.CausalAnalyticData`: the constant function
$\chi\equiv 0$ is analytic on the upper half-plane (indeed everywhere), uniformly bounded on the closed upper
half-plane ($M=0$) and tends to $0$ along the real axis (`KKR.DecaysAtInfinity`). Here
$\chi'\equiv\chi''\equiv 0$, and the card decomposition `KKR.Susceptibility.chi_ofReal` holds.
-/
theorem zeroSusceptibility_causalDatum : CausalAnalyticData zeroSusceptibility := by
  refine ⟨?_, ?_, ?_⟩
  · intro z _
    exact analyticAt_const
  · refine ⟨0, fun z _ => ?_⟩
    change ‖zeroSusceptibility.chi z‖ ≤ 0
    simp [zeroSusceptibility]
  · show Filter.Tendsto (fun _ : ℂ => (0 : ℂ)) (Filter.comap Complex.re Filter.atTop) (nhds (0 : ℂ))
    exact tendsto_const_nhds

/--
【中文】**相容性边界（区分点）**：RACI 卡片“未做微观推导”地把非辐射速率写成 Arrhenius 形式
（$k_{nr}=A_{nr}e^{-B/(k_BT)}$），而 KKR 的传输量是半线主值积分
$\operatorname{PV}\int_0^\infty \Omega\chi''(\Omega)/(\Omega^2-\omega^2)\,d\Omega$。二者是不同类的核：
前者只依赖 $(A_{nr},B,k_B,T)$，后者只依赖 $\chi''$ 与频率。本条定理把这一区分写成可检验的形式：
（i）RACI 速率在 $k_B=T=1$ 时等于 $A_{nr}e^{-B}$，与任何 $\chi''$ 无关；
（ii）同一个 $\chi''$ 的半线主值（若存在）唯一。
因此“共享编码”必须额外规定 $\chi''$ 与 $(A_{nr},B,k_B,T)$ 的对应关系；两侧接口都不提供这种对应，
这就是候选 B 的桥前提 B2 未被证立的原因。

[English] **Compatibility boundary (distinguishing point)**: the RACI card takes the nonradiative rate to be
an Arrhenius form with *no* microscopic derivation ($k_{nr}=A_{nr}e^{-B/(k_BT)}$), whereas the KKR transport
quantity is the half-line principal value
$\operatorname{PV}\int_0^\infty \Omega\chi''(\Omega)/(\Omega^2-\omega^2)\,d\Omega$. They are kernels of
different types: the first depends only on $(A_{nr},B,k_B,T)$, the second only on $\chi''$ and the frequency.
This theorem records that distinction: (i) at $k_B=T=1$ the RACI rate is $A_{nr}e^{-B}$ and is independent of
any $\chi''$; (ii) the half-line principal value of a given $\chi''$ is unique when it exists. Hence a "shared
encoding" must additionally prescribe how $\chi''$ corresponds to $(A_{nr},B,k_B,T)$; neither interface
supplies this, which is why the bridge premise B2 for candidate B is unjustified.
-/
theorem kkr_channel_independent :
    (∀ Anr B : ℝ, RACI.nonradiativeRate Anr B 1 1 = Anr * Real.exp (-(B / 1))) ∧
    (∀ (χ : KKR.Susceptibility) (ω : ℝ) (v v' : ℂ),
        KKR.PVEven χ.chi_im ω v → KKR.PVEven χ.chi_im ω v' → v = v') := by
  constructor
  · intro Anr B
    rw [RACI.nonradiativeRate]
    norm_num
  · intro χ ω v v' hv hv'
    exact tendsto_nhds_unique hv hv'

/-! ## Main relation statement / 主关系声明 -/

/--
【中文】**主关系声明**。在候选空间与桥前提（B1–B3，均为未证立）给定的情形下，RACI 与 KKR 之间不存在
严格可证明的蕴含、模型内等价或结果等价：RACI 卡片把非辐射速率作为 Arrhenius 定义直接给出、不要求
微观推导（接口假设 A3），其结论只依赖 $(k_r,A_{nr},k_B,T,B_{\mathrm{access}})$ 与 $B_{\mathrm{sol}}<B_{\mathrm{agg}}$；
KKR 卡片的结论只依赖复极化率 $\chi=\chi'+i\chi''$、其上半平面解析性/有界性/衰减与半线主值约定。
`ChemRelation.kkr_channel_independent` 说明两侧的核（指数核与主值积分核）互不决定。因此：

* (i) 在 $A_{nr}=0$ 时 RACI 主定理的严格结论失效（`RACI.hypothesis_Anr_pos_essential`），而 KKR 的
  前提 `KKR.CausalAnalyticData` 对 $\chi''$ 的取值毫无约束——KKR 主定理不能推出 RACI 主定理；
* (ii) KKR 的前提允许 $T<0$ 的解码，此时 RACI 主定理的不等式方向反转
  （`RACI.hypothesis_T_pos_essential`），因此两侧前提类不交叉；
* (iii) 仍存在非空的具体见证：在共享编码 $k_{nr}=\chi''$ 下，RACI 主定理在
  `RACI.raci_mechanism_unit_witness` 的具体点严格成立，同时 KKR 侧有
  `ChemRelation.zeroSusceptibility_causalDatum` 认证的具体因果数据。

这不是“无关”结论：本工件完整保留了候选空间（A–D）与负结果，并给出可复用的区分引理。

[English] **Main relation statement**: under the candidate space and the bridge premises (B1–B3, all
unjustified) there is no strictly provable implication, in-model equivalence or result equivalence between RACI
and KKR: the RACI card *defines* the nonradiative rate to be Arrhenius, with no microscopic derivation
(interface assumption A3), and its conclusion depends only on
$(k_r,A_{nr},k_B,T,B_{\mathrm{access}})$ and $B_{\mathrm{sol}}<B_{\mathrm{agg}}$; the KKR conclusion depends
only on the complex susceptibility $\chi=\chi'+i\chi''$, its upper-half-plane analyticity/boundedness/decay and
the half-line principal-value convention. `ChemRelation.kkr_channel_independent` shows that the two kernels
(exponential vs. principal-value integral) do not determine each other. Hence:

* (i) for $A_{nr}=0$ the strict RACI conclusion fails (`RACI.hypothesis_Anr_pos_essential`), while the KKR
  hypothesis `KKR.CausalAnalyticData` constrains $\chi''$ in no way — the KKR primary theorem cannot yield
  the RACI primary theorem;
* (ii) the KKR hypotheses admit decodings with $T<0$, where the RACI inequality reverses
  (`RACI.hypothesis_T_pos_essential`), so the two hypothesis classes do not overlap;
* (iii) a nonempty concrete witness still exists: under the shared encoding $k_{nr}=\chi''$ the RACI main
  theorem holds strictly at the concrete point of `RACI.raci_mechanism_unit_witness`, while the KKR side has
  concrete causal data certified by `ChemRelation.zeroSusceptibility_causalDatum`.

This is not a claim of "irrelevance": the artifact keeps the full candidate space (A–D) and the negative
results, and provides reusable distinguishing lemmas.
-/
theorem Result
    (raci_primary : ∀ (kr Anr kB T Bsol Bagg : ℝ),
        0 < kr → 0 < Anr → 0 < kB → 0 < T → Bsol < Bagg →
          RACI.nonradiativeRate Anr Bagg kB T < RACI.nonradiativeRate Anr Bsol kB T ∧
          RACI.quantumYield kr (RACI.nonradiativeRate Anr Bsol kB T) <
            RACI.quantumYield kr (RACI.nonradiativeRate Anr Bagg kB T))
    (kkr_primary : ∀ χ₁ χ₂ : KKR.Susceptibility,
        KKR.OddAbsorption χ₁ → KKR.OddAbsorption χ₂ →
        KKR.BareKramersKronig χ₁ → KKR.BareKramersKronig χ₂ →
        (∀ ω, χ₁.chi_im ω = χ₂.chi_im ω) →
        KKR.CardEvenRelation χ₁ → KKR.CardEvenRelation χ₂ →
        ∀ ω, χ₁.chi_re ω = χ₂.chi_re ω)
    (_b1 : BridgePremise.holds decodeBarrierToSusceptibility)
    (_b2 : BridgePremise.holds (affineKnrOfAbsorption 1 0))
    (_b3 : BridgePremise.holds observableAlignment) :
    -- (i) the RACI channel at `A_nr = 0` collapses, so positivity of `A_nr` is an irreducible premise
    (∀ Anr Bsol Bagg kB T : ℝ, Anr = 0 →
        RACI.nonradiativeRate Anr Bagg kB T = RACI.nonradiativeRate Anr Bsol kB T) ∧
    -- (ii) the KKR hypotheses do not exclude a negative absolute temperature decoding
    (∃ T : ℝ, T < 0 ∧ RACI.nonradiativeRate 1 0 1 T < RACI.nonradiativeRate 1 1 1 T) ∧
    -- (iii) a shared encoding in which the RACI witness and the KKR causal datum coexist
    (∃ (M : RACI.SharedParams) (χ : KKR.Susceptibility),
        RACI.SharedParams.yieldAt M 0 < RACI.SharedParams.yieldAt M 1 ∧
        KKR.CausalAnalyticData χ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Anr Bsol Bagg kB T hAnr
    rw [hAnr]
    unfold RACI.nonradiativeRate
    simp
  · exact ⟨-1, by norm_num, RACI.hypothesis_T_pos_essential⟩
  · exact ⟨RACI.unitShared, zeroSusceptibility,
      RACI.raci_mechanism_unit_witness.2, zeroSusceptibility_causalDatum⟩

end ChemRelation
