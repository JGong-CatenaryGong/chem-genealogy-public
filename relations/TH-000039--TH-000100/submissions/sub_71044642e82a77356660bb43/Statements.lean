/-
  ChemRelation — primary declaration, compatibility boundary and concrete
  witness for the relation between TH-000039 "Stokes Shift" v3 and
  TH-000100 "Strickler–Berg Integrated Absorption–Emission Relation" v3.

  The endpoints are NOT equivalent theories and neither implies the other.
  Inside the explicitly declared candidate space (a two-line constant-moment
  band whose line wavenumbers are the decoded left vertical transition
  energies) and under the explicit hypothesis `bridgePremise`, the two
  interfaces are strictly composable, and their observables are provably
  distinguishable.

  【中文】两端不是等价理论，也互不蕴含。在明确声明的候选空间与显式桥前提
  `bridgePremise` 下，两端接口可严格组合，且两侧可观测量可严格证明可区分。

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs

namespace ChemRelation

open scoped BigOperators

/-- 【中文】**主关系陈述**：在显式桥前提下，左端 Stokes 位移等于桥带两线
波数差且等于 $2\lambda$（左端 `StokesShift.stokes_shift_eq_two_lambda`）；
右端桥带速率等于两线速率之和（右端 `SB.strickler_berg_theorem`），并等于
$\kappa n^2(g_l/g_u)g(2e_{00}^3+6e_{00}\lambda^2)$ 且严格为正。

[English] **Primary relation statement**: under the explicit bridge premise,
the left Stokes shift equals the separation of the two bridged line
wavenumbers and equals $2\lambda$ (left
`StokesShift.stokes_shift_eq_two_lambda`); the right bridged band rate equals
the sum of the two line rates (right `SB.strickler_berg_theorem`), equals
$\kappa n^2(g_l/g_u)g(2e_{00}^3+6e_{00}\lambda^2)$, and is strictly positive. -/
def ResultStatement (lam e00 kappa n gl gu g : ℝ) : Prop :=
  bridgePremise lam e00 kappa n gl gu g →
    StokesShift.stokesShift lam e00 = bridgeNu lam e00 0 - bridgeNu lam e00 1 ∧
    StokesShift.stokesShift lam e00 = 2 * lam ∧
    bridgedBandRate kappa n gl gu g lam e00 =
      ∑ i, SB.lineRate kappa n gl gu g (bridgeNu lam e00 i) ∧
    bridgedBandRate kappa n gl gu g lam e00 =
      kappa * n ^ 2 * (gl / gu) * g *
        ((lam + e00) ^ 3 + (e00 - lam) ^ 3) ∧
    bridgedBandRate kappa n gl gu g lam e00 =
      kappa * n ^ 2 * (gl / gu) * g * (2 * e00 ^ 3 + 6 * e00 * lam ^ 2) ∧
    0 < bridgedBandRate kappa n gl gu g lam e00

/-- 【中文】**主声明**：组合两端已接受接口得到的严格结论（条件组合 +
可区分性的代数基础）。[English] **Primary declaration**: the strict result
obtained by composing the two accepted interfaces (conditional composition
and the algebraic basis of distinguishability). -/
theorem Result (lam e00 kappa n gl gu g : ℝ) :
    ResultStatement lam e00 kappa n gl gu g := by
  intro hb
  exact ⟨shift_eq_line_separation lam e00,
    StokesShift.stokes_shift_eq_two_lambda lam e00,
    bridgedBandRate_eq_sum_lineRates hb,
    bridgedBandRate_eq_polynomial hb,
    bridgedBandRate_eq_cubic hb,
    bridgedBandRate_pos hb⟩

/-- 【中文】**相容性边界引理**：$e_{00}\le\lambda$ 时桥前提不可满足，右端
正波数假设失效；关系结论只在 $0<\lambda<e_{00}$ 的兼容交集内成立。
[English] **Compatibility boundary lemma**: for $e_{00}\le\lambda$ the bridge
premise is unsatisfiable and the right positive-wavenumber hypothesis fails;
the relation holds only in the compatible intersection $0<\lambda<e_{00}$. -/
theorem BridgeBoundary (lam e00 kappa n gl gu g : ℝ) (hle : e00 ≤ lam) :
    ¬ bridgePremise lam e00 kappa n gl gu g :=
  bridgePremise_impossible_of_e00_le_lam hle

/-- 【中文】恒定矩谱形前提实质性引理（右端
`SB.demo_flat_ne_constMomentShape`）。[English] Load-bearing lemma for the
constant-moment shape premise (right `SB.demo_flat_ne_constMomentShape`). -/
theorem ShapePremiseLoadBearing :
    ∃ nu F : Fin 2 → ℝ,
      SB.avgInvCube nu F ≠ SB.avgInvCube nu (SB.constMomentShape nu) :=
  shapePremise_loadBearing

/-- 【中文】**可区分性陈述**：存在两个满足全部桥前提的模型，左端 Stokes
位移相同而右端桥带速率不同。[English] **Distinguishability statement**:
there are two models satisfying all bridge premises with the same left Stokes
shift but different right bridged band rates. -/
def DistinguishabilityStatement : Prop :=
  ∃ (lam e00₁ e00₂ kappa n gl gu g : ℝ),
    e00₁ ≠ e00₂ ∧
    bridgePremise lam e00₁ kappa n gl gu g ∧
    bridgePremise lam e00₂ kappa n gl gu g ∧
    StokesShift.stokesShift lam e00₁ = StokesShift.stokesShift lam e00₂ ∧
    bridgedBandRate kappa n gl gu g lam e00₁ ≠
      bridgedBandRate kappa n gl gu g lam e00₂

/-- 【中文】**可区分性定理**：左端可观测量不决定右端可观测量；在候选空间
内两者不构成观测等价，也不构成结果等价或模型内等价。
[English] **Distinguishability theorem**: the left observable does not
determine the right one; within the candidate space they are neither
observationally equivalent nor result-equivalent nor model-equivalent. -/
theorem Distinguishable : DistinguishabilityStatement := distinguishable

/-- 【中文】**非空具体见证陈述**：$\lambda=1$，$e_{00}=3$ 与 $e_{00}=4$，
$\kappa=$ `SB.kappaSB`，$n=7/5$，$g_l=g_u=g=1$。两个桥前提均成立，位移均为
$2$，而桥带速率不相同，速率为正；因此主结果不是空前提下的恒真式。
[English] **Non-empty concrete witness statement**: $\lambda=1$, $e_{00}=3$
and $e_{00}=4$, $\kappa=$ `SB.kappaSB`, $n=7/5$, $g_l=g_u=g=1$. Both bridge
premises hold, both shifts are $2$, the bridged rates differ and are positive;
hence the primary result is not vacuous. -/
def WitnessStatement : Prop :=
  bridgePremise 1 3 SB.kappaSB (7 / 5) 1 1 1 ∧
  bridgePremise 1 4 SB.kappaSB (7 / 5) 1 1 1 ∧
  StokesShift.stokesShift 1 3 = 2 ∧
  StokesShift.stokesShift 1 4 = 2 ∧
  bridgedBandRate SB.kappaSB (7 / 5) 1 1 1 1 3 ≠
    bridgedBandRate SB.kappaSB (7 / 5) 1 1 1 1 4 ∧
  0 < bridgedBandRate SB.kappaSB (7 / 5) 1 1 1 1 3 ∧
  0 < bridgedBandRate SB.kappaSB (7 / 5) 1 1 1 1 4

/-- 【中文】**非空具体见证**（证明）：波数为 $(4,2)$ 与 $(5,3)$ 的两条
谱线带，位移同为 $2$，速率分别为正且互不相同。
[English] **Non-empty concrete witness** (proof): two-line bands with
wavenumbers $(4,2)$ and $(5,3)$, the same shift $2$, and distinct positive
rates. -/
theorem Witness : WitnessStatement := by
  refine ⟨witness_bridgePremise₁, witness_bridgePremise₂, ?_, ?_,
    witness_rates_differ, bridgedBandRate_pos witness_bridgePremise₁,
    bridgedBandRate_pos witness_bridgePremise₂⟩
  · exact (witness_shift_values.1)
  · exact (witness_shift_values.2.1)

/-- 【中文】主结果在第一个具体见证上的实例（非空性）。
[English] Instance of the primary result on the first concrete witness
(non-vacuity). -/
theorem Witness_result :
    ResultStatement 1 3 SB.kappaSB (7 / 5) 1 1 1 :=
  Result 1 3 SB.kappaSB (7 / 5) 1 1 1

end ChemRelation
