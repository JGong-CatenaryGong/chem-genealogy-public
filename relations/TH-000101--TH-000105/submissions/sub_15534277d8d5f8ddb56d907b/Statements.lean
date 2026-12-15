/-
  Main declaration for the relation between TH-000101 and TH-000105.

  The result proved here is a **separating (negative) relation**: under any
  candidate alignment of the real, continuum-normalized Fano profile with a
  Kramers–Kronig susceptibility component, the Fano profile's nonzero continuum
  asymptote and its parity obstruct the Kramers–Kronig analytic datum.  No
  positive model equivalence, result equivalence, or implication between the
  two accepted artifacts is asserted.  The candidate alignments themselves are
  explicit bridge predicates in `Definitions.lean`; they are tested, not
  assumed.

  本文件给出 TH-000101 与 TH-000105 之间关系的主声明与具体见证。此处证明的是
  **分离（否定）关系**：在把实值、连续谱归一的 Fano 线型与 Kramers–Kronig 极化率
  分量作任何候选识别时，Fano 线型的非零连续谱渐近值与宇称都会阻碍
  Kramers–Kronig 解析数据。本关系不声称两种已接受工件之间存在正向的模型内等价、
  结果等价或蕴含。候选识别本身是 `Definitions.lean` 中的显式桥谓词；它们被检验，
  而非被假设。
-/
import Proofs

namespace ChemRelation

/-- **Main declaration: separating relation between Kramers–Kronig causal
optical response and the ideal Fano profile.**

Let `D ≠ 0` be a nonzero Fano scale, `q` the real asymmetry parameter and
`lam ≠ 0` a nonzero real rescaling of the frequency axis.  Then:

1. no Kramers–Kronig susceptibility with a causal analytic upper-half-plane
   datum can have its absorption part equal to the rescaled Fano profile;
2. no such susceptibility can have its dispersion part equal to the rescaled
   Fano profile;
3. no susceptibility satisfying the bare Kramers–Kronig relations can have its
   whole real-frequency value equal to the rescaled Fano profile;
4. the absorption part of a susceptibility equal to the rescaled Fano profile
   can never be odd (`KKR.OddAbsorption`), so it cannot come from a
   conjugate-symmetric susceptibility.

The proof uses the right-hand limit `FANO.profile D q ε → D^2` and the
left-hand explicit decay field of `KKR.CausalAnalyticData`, its bare even
Kramers–Kronig relation and its `KKR.OddAbsorption` definition.

  **主声明：Kramers–Kronig 因果光学响应与理想 Fano 线型的分离关系。**

  设 `D ≠ 0` 为 Fano 尺度，`q` 为实非对称参数，`lam ≠ 0` 为频率轴的非零实缩放。
  则：
  1. 不存在带因果解析上半平面数据的 Kramers–Kronig 极化率，其吸收部分等于缩放
     Fano 线型；
  2. 不存在这样的极化率，其色散部分等于缩放 Fano 线型；
  3. 不存在满足裸 Kramers–Kronig 关系的极化率，其在实频处的整体取值等于缩放
     Fano 线型；
  4. 吸收部分等于缩放 Fano 线型的极化率不可能具有奇吸收
     （`KKR.OddAbsorption`），因而不能来自共轭对称极化率。

  证明使用右工件的极限 `FANO.profile D q ε → D^2`，以及左工件
  `KKR.CausalAnalyticData` 的显式衰减字段、裸偶部 Kramers–Kronig 关系与
  `KKR.OddAbsorption` 定义。 -/
theorem Result (D q lam : ℝ) (hD : D ≠ 0) (hlam : lam ≠ 0) :
    (¬ ∃ χ : KKR.Susceptibility,
        AbsorptionProfileBridge D q lam χ ∧ KKR.CausalAnalyticData χ) ∧
    (¬ ∃ χ : KKR.Susceptibility,
        DispersionProfileBridge D q lam χ ∧ KKR.CausalAnalyticData χ) ∧
    (¬ ∃ χ : KKR.Susceptibility,
        RealProfileBridge D q lam χ ∧ KKR.BareKramersKronig χ) ∧
    (∀ χ : KKR.Susceptibility,
        AbsorptionProfileBridge D q lam χ → ¬ KKR.OddAbsorption χ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨χ, hbridge, hdata⟩
    exact not_decays_of_im_profile D q lam hD hlam χ hbridge hdata.decay
  · rintro ⟨χ, hbridge, hdata⟩
    exact not_decays_of_re_profile D q lam hD hlam χ hbridge hdata.decay
  · rintro ⟨χ, hbridge, hbare⟩
    exact not_bare_of_real_profile D q lam hD hlam χ hbridge hbare
  · intro χ hbridge hodd
    exact not_odd_of_im_profile D q lam hD hlam χ hbridge hodd

namespace Witness

noncomputable section

/-- Concrete susceptibility whose real-frequency value is the `D=1, q=0` Fano
profile and whose imaginary part is identically zero.

  一个具体极化率，其实频取值为 `D=1, q=0` 的 Fano 线型，虚部恒为零。 -/
def realFanoWitness : KKR.Susceptibility :=
  ofComponents (fun ω : ℝ => FANO.profile 1 0 ω) (fun _ : ℝ => 0)

/-- Concrete susceptibility whose absorption part is the `D=1, q=0` Fano profile
and whose dispersion part is identically zero.

  一个具体极化率，其吸收部分为 `D=1, q=0` 的 Fano 线型，色散部分恒为零。 -/
def absorptionFanoWitness : KKR.Susceptibility :=
  ofComponents (fun _ : ℝ => 0) (fun ω : ℝ => FANO.profile 1 0 ω)

/-- **Non-empty concrete witness.**  Take `D = 1`, `q = 0`, `lam = 1`.  The two
concrete susceptibilities above satisfy the complete-real-profile bridge and
the absorption-profile bridge respectively.  They fail the bare
Kramers–Kronig relations and the causal analytic datum, as the main theorem
predicts.  Thus the candidate bridges are satisfiable, and the negative result
is not vacuous.

  **非空具体见证。** 取 `D=1`、`q=0`、`lam=1`。上述两个具体极化率分别满足完整实频
  桥与吸收分量桥；它们不满足裸 Kramers–Kronig 关系与因果解析数据，与主定理一致。
  因此候选桥是可满足的，否定性结论并非空泛。 -/
theorem witness_Result :
    RealProfileBridge 1 0 1 realFanoWitness ∧
    AbsorptionProfileBridge 1 0 1 absorptionFanoWitness ∧
    ¬ KKR.BareKramersKronig realFanoWitness ∧
    ¬ KKR.CausalAnalyticData absorptionFanoWitness := by
  have hR : RealProfileBridge 1 0 1 realFanoWitness := by
    intro ω
    simp [realFanoWitness, ofComponents]
  have hA : AbsorptionProfileBridge 1 0 1 absorptionFanoWitness := by
    intro ω
    simp [absorptionFanoWitness, ofComponents]
  have hres := Result 1 0 1 (by norm_num) (by norm_num)
  refine ⟨hR, hA, ?_, ?_⟩
  · intro hbare
    exact hres.2.2.1 ⟨realFanoWitness, hR, hbare⟩
  · intro hdata
    exact hres.1 ⟨absorptionFanoWitness, hA, hdata⟩

end

end Witness

end ChemRelation
