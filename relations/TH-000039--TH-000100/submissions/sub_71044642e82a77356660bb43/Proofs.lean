/-
  ChemRelation — supporting proofs of the bridge between
  TH-000039 "Stokes Shift" (Stokes 位移) v3 and
  TH-000100 "Strickler–Berg Integrated Absorption–Emission Relation" v3.

  All lemmas below compose accepted declarations of BOTH endpoints; nothing is
  axiomatic.  In particular `SB.strickler_berg_theorem`,
  `SB.bandRate_eq_sum_lineRates_constFun`, `SB.bandRate_pos`,
  `StokesShift.stokesShift_eq_abs_sub_em`,
  `StokesShift.stokes_shift_eq_two_lambda`,
  `StokesShift.stokes_shift_independent_of_e00` are used by name.

  【中文】以下引理全部组合两端已接受的声明，没有引入公理。

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Definitions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace ChemRelation

open scoped BigOperators

/-! ## B1 decoding: the two line wavenumbers of the bridged band -/

/-- 【中文】解码后的吸收线波数是 $\lambda+e_{00}$（左端
`StokesShift.absorptionEnergy_eq`）。[English] The decoded absorption line
wavenumber is $\lambda+e_{00}$ (left `StokesShift.absorptionEnergy_eq`). -/
theorem bridgeNu_zero (lam e00 : ℝ) : bridgeNu lam e00 0 = lam + e00 := by
  simp [bridgeNu, nuOfEnergy, vertEnergy, StokesShift.absorptionEnergy_eq]

/-- 【中文】解码后的发射线波数是 $e_{00}-\lambda$（左端
`StokesShift.emissionEnergy_eq`）。[English] The decoded emission line
wavenumber is $e_{00}-\lambda$ (left `StokesShift.emissionEnergy_eq`). -/
theorem bridgeNu_one (lam e00 : ℝ) : bridgeNu lam e00 1 = e00 - lam := by
  simp [bridgeNu, nuOfEnergy, vertEnergy, StokesShift.emissionEnergy_eq]

/-- 【中文】左端 Stokes 位移恰好是桥带两条谱线的波数差；这是两端接口的
第一个显式符号映射。[English] The left Stokes shift is exactly the separation
of the two bridged line wavenumbers; the first explicit symbol mapping between
the two interfaces. -/
theorem shift_eq_line_separation (lam e00 : ℝ) :
    StokesShift.stokesShift lam e00 = bridgeNu lam e00 0 - bridgeNu lam e00 1 := by
  rw [StokesShift.stokesShift_eq_abs_sub_em, bridgeNu_zero, bridgeNu_one,
    StokesShift.absorptionEnergy_eq, StokesShift.emissionEnergy_eq]

/-! ## Composing the right endpoint's band theorem with the bridge -/

/-- 【中文】桥前提给出右端 `SB.strickler_berg_theorem` 所需的正波数假设。
[English] The bridge premise supplies the positive-wavenumber hypothesis of
the right `SB.strickler_berg_theorem`. -/
theorem bridge_hnu {lam e00 kappa n gl gu g : ℝ}
    (hb : bridgePremise lam e00 kappa n gl gu g) :
    ∀ i : Fin 2, 0 < bridgeNu lam e00 i := by
  rcases hb with ⟨_, _, _, _, _, _, _, hnu, _, _⟩
  exact hnu

/-- 【中文】右端主定理 `SB.strickler_berg_theorem` 在桥带上的实例；用
`SB.ConstantTransitionMoment` 版本 `SB.bandRate_eq_sum_lineRates` 也一致。
[English] Instance of the right main theorem `SB.strickler_berg_theorem` on
the bridged band; consistent with the `SB.ConstantTransitionMoment` version
`SB.bandRate_eq_sum_lineRates`. -/
theorem bridgedBandIdentityStatement {lam e00 kappa n gl gu g : ℝ}
    (hb : bridgePremise lam e00 kappa n gl gu g) :
    SB.BandIdentityStatement kappa n gl gu g (bridgeNu lam e00) := by
  exact SB.strickler_berg_theorem (by norm_num : 0 < 2) (bridgeNu lam e00)
    (bridge_hnu hb) kappa n gl gu g

/-- 【中文】桥带速率等于两条谱线速率之和（右端
`SB.bandRate_eq_sum_lineRates_constFun` 与 `SB.lineRate`）。
[English] The bridged band rate equals the sum of the two line rates (right
`SB.bandRate_eq_sum_lineRates_constFun` and `SB.lineRate`). -/
theorem bridgedBandRate_eq_sum_lineRates {lam e00 kappa n gl gu g : ℝ}
    (hb : bridgePremise lam e00 kappa n gl gu g) :
    bridgedBandRate kappa n gl gu g lam e00 =
      ∑ i, SB.lineRate kappa n gl gu g (bridgeNu lam e00 i) := by
  change SB.bandRate kappa n gl gu (bridgeNu lam e00)
      (SB.constMomentShape (bridgeNu lam e00)) (fun _ : Fin 2 => g) =
    ∑ i, SB.lineRate kappa n gl gu g (bridgeNu lam e00 i)
  exact bridgedBandIdentityStatement hb

/-- 【中文】把右端带恒等式与左端能量求值合并：桥带速率是
$\kappa n^2(g_l/g_u)g\big((\lambda+e_{00})^3+(e_{00}-\lambda)^3\big)$。
[English] Combining the right band identity with the left energy evaluations:
the bridged band rate is
$\kappa n^2(g_l/g_u)g\big((\lambda+e_{00})^3+(e_{00}-\lambda)^3\big)$. -/
theorem bridgedBandRate_eq_polynomial {lam e00 kappa n gl gu g : ℝ}
    (hb : bridgePremise lam e00 kappa n gl gu g) :
    bridgedBandRate kappa n gl gu g lam e00 =
      kappa * n ^ 2 * (gl / gu) * g *
        ((lam + e00) ^ 3 + (e00 - lam) ^ 3) := by
  rw [bridgedBandRate_eq_sum_lineRates hb]
  simp only [SB.lineRate, Fin.sum_univ_two, bridgeNu_zero, bridgeNu_one]
  ring

/-- 【中文】展开立方：桥带速率为
$\kappa n^2(g_l/g_u)g(2e_{00}^3+6e_{00}\lambda^2)$，显式依赖 $e_{00}$，而左端
Stokes 位移 $2\lambda$ 不依赖 $e_{00}$。这是可区分性的代数来源。
[English] Expanding the cubes: the bridged band rate is
$\kappa n^2(g_l/g_u)g(2e_{00}^3+6e_{00}\lambda^2)$, explicitly dependent on
$e_{00}$, whereas the left Stokes shift $2\lambda$ does not.  This is the
algebraic source of distinguishability. -/
theorem bridgedBandRate_eq_cubic {lam e00 kappa n gl gu g : ℝ}
    (hb : bridgePremise lam e00 kappa n gl gu g) :
    bridgedBandRate kappa n gl gu g lam e00 =
      kappa * n ^ 2 * (gl / gu) * g * (2 * e00 ^ 3 + 6 * e00 * lam ^ 2) := by
  rw [bridgedBandRate_eq_polynomial hb]
  ring

/-- 【中文】右端 `SB.bandRate_pos` 保证桥带速率严格为正。
[English] Right `SB.bandRate_pos` gives strict positivity of the bridged rate. -/
theorem bridgedBandRate_pos {lam e00 kappa n gl gu g : ℝ}
    (hb : bridgePremise lam e00 kappa n gl gu g) :
    0 < bridgedBandRate kappa n gl gu g lam e00 := by
  rcases hb with ⟨_, _, hk, hn, hgl, hgu, hg, hnu, _, _⟩
  have h := SB.bandRate_pos (N := 2) (by norm_num : 0 < 2)
    (nu := bridgeNu lam e00) (eps := fun _ : Fin 2 => g) hnu
    (fun _ : Fin 2 => hg) (kappa := kappa) (n := n) (gl := gl) (gu := gu)
    hk hn hgl hgu
  change 0 < SB.bandRate kappa n gl gu (bridgeNu lam e00)
    (SB.constMomentShape (bridgeNu lam e00)) (fun _ : Fin 2 => g)
  exact h

/-! ## Compatibility boundary: where the bridge cannot be used -/

/-- 【中文】**排除点引理**：若 $e_{00}\le\lambda$，解码后的发射波数
$e_{00}-\lambda$ 非正，右端所有带定理所需的 `hnu` 失效，因此桥前提不可满足；
关系结论只在 $0<\lambda<e_{00}$ 的兼容区间内成立。
[English] **Exclusion lemma**: if $e_{00}\le\lambda$, the decoded emission
wavenumber $e_{00}-\lambda$ is nonpositive and the `hnu` required by all right
band theorems fails, so the bridge premise is unsatisfiable; the relation
holds only in the compatible regime $0<\lambda<e_{00}$. -/
theorem bridgePremise_impossible_of_e00_le_lam {lam e00 kappa n gl gu g : ℝ}
    (hle : e00 ≤ lam) : ¬ bridgePremise lam e00 kappa n gl gu g := by
  intro hb
  have hpos := (bridge_hnu hb) (1 : Fin 2)
  rw [bridgeNu_one] at hpos
  linarith

/-- 【中文】恒定矩谱形前提是实质性的：右端
`SB.demo_flat_ne_constMomentShape` 给出同一示例谱带上平坦权重与
$\tilde\nu^3$ 权重的不同谱平均；离开 B2 后带恒等式不再自动成立。
[English] The constant-moment shape premise is load-bearing: the right
`SB.demo_flat_ne_constMomentShape` gives different spectral averages for flat
and $\tilde\nu^3$ weights on the same demo band; outside B2 the band identity
does not hold automatically. -/
theorem shapePremise_loadBearing :
    ∃ nu F : Fin 2 → ℝ,
      SB.avgInvCube nu F ≠ SB.avgInvCube nu (SB.constMomentShape nu) := by
  exact ⟨SB.demoNu, fun _ => (1 : ℝ), SB.demo_flat_ne_constMomentShape⟩

/-! ## Concrete non-empty witnesses -/

/-- 【中文】具体见证一：$\lambda=1,e_{00}=3$，桥带波数 $(4,2)$，
$\kappa=$ `SB.kappaSB`，$n=7/5$，$g_l=g_u=g=1$；桥前提全部成立。
[English] Concrete witness one: $\lambda=1,e_{00}=3$, bridged wavenumbers
$(4,2)$, $\kappa=$ `SB.kappaSB`, $n=7/5$, $g_l=g_u=g=1$; all bridge premises
hold. -/
theorem witness_bridgePremise₁ : bridgePremise 1 3 SB.kappaSB (7 / 5) 1 1 1 := by
  refine ⟨by norm_num, by norm_num, SB.kappaSB_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      norm_num [bridgeNu, nuOfEnergy, vertEnergy,
        StokesShift.absorptionEnergy_eq, StokesShift.emissionEnergy_eq]
  · intro i; rfl
  · refine ⟨1, ?_⟩
    intro i; rfl

/-- 【中文】具体见证二：同一 $\lambda$、同一右端参数、$e_{00}=4$，
桥带波数 $(5,3)$。[English] Concrete witness two: the same $\lambda$ and
right parameters with $e_{00}=4$, bridged wavenumbers $(5,3)$. -/
theorem witness_bridgePremise₂ : bridgePremise 1 4 SB.kappaSB (7 / 5) 1 1 1 := by
  refine ⟨by norm_num, by norm_num, SB.kappaSB_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      norm_num [bridgeNu, nuOfEnergy, vertEnergy,
        StokesShift.absorptionEnergy_eq, StokesShift.emissionEnergy_eq]
  · intro i; rfl
  · refine ⟨1, ?_⟩
    intro i; rfl

/-- 【中文】非空具体见证下的位移与速率数值：位移 $2$（左端
`StokesShift.stokes_shift_eq_two_lambda`），两条谱线波数差也是 $2$。
[English] Numerical witness: the shift is $2$ (left
`StokesShift.stokes_shift_eq_two_lambda`), which is also the separation of the
two bridged line wavenumbers. -/
theorem witness_shift_values :
    StokesShift.stokesShift 1 3 = 2 ∧ StokesShift.stokesShift 1 4 = 2 ∧
      bridgeNu 1 3 0 - bridgeNu 1 3 1 = 2 := by
  refine ⟨by simpa using (StokesShift.stokes_shift_eq_two_lambda 1 3),
    by simpa using (StokesShift.stokes_shift_eq_two_lambda 1 4), ?_⟩
  rw [bridgeNu_zero, bridgeNu_one]
  norm_num

/-- 【中文】**可区分性核心计算**：两个具体模型满足全部桥前提且左端 Stokes
位移相同（左端 `StokesShift.stokes_shift_independent_of_e00`），但右端桥带
速率不同；因此两侧可观测量不互为函数，不构成观测等价。
[English] **Core distinguishability computation**: the two concrete models
satisfy all bridge premises and have the same left Stokes shift (left
`StokesShift.stokes_shift_independent_of_e00`), yet their right bridged band
rates differ; hence the two observables are not functions of each other and
observational equivalence fails. -/
theorem witness_rates_differ :
    bridgedBandRate SB.kappaSB (7 / 5) 1 1 1 1 3 ≠
      bridgedBandRate SB.kappaSB (7 / 5) 1 1 1 1 4 := by
  have h3 := bridgedBandRate_eq_polynomial witness_bridgePremise₁
  have h4 := bridgedBandRate_eq_polynomial witness_bridgePremise₂
  intro heq
  rw [h3, h4] at heq
  norm_num [SB.kappaSB] at heq

/-- 【中文】可区分性的全称化陈述（存在见证）。
[English] Existential form of the distinguishability statement. -/
theorem distinguishable :
    ∃ (lam e00₁ e00₂ kappa n gl gu g : ℝ),
      e00₁ ≠ e00₂ ∧
      bridgePremise lam e00₁ kappa n gl gu g ∧
      bridgePremise lam e00₂ kappa n gl gu g ∧
      StokesShift.stokesShift lam e00₁ = StokesShift.stokesShift lam e00₂ ∧
      bridgedBandRate kappa n gl gu g lam e00₁ ≠
        bridgedBandRate kappa n gl gu g lam e00₂ := by
  exact ⟨1, 3, 4, SB.kappaSB, 7 / 5, 1, 1, 1, by norm_num,
    witness_bridgePremise₁, witness_bridgePremise₂,
    StokesShift.stokes_shift_independent_of_e00 1 3 4,
    witness_rates_differ⟩

end ChemRelation
