/-
  ChemRelation — bridge definitions for the relation between
  TH-000039 "Stokes Shift" (Stokes 位移) v3 and
  TH-000100 "Strickler–Berg Integrated Absorption–Emission Relation" v3.

  The bridge is a purely mathematical decoding convention, NOT a new physical
  law: the two vertical transition energies of the accepted left model are
  read as the two line wavenumbers of a two-component band of the accepted
  right model, using one coherent numerical unit.  No Planck-constant
  conversion, solvent model or spectral shape is invented.

  【中文】本桥是纯数学的解码约定，不是新的物理定律：把左端已接受模型的两
  个垂直跃迁能量按同一相干数值单位读作右端已接受模型的两条振动谱线的波
  数。不引入 Planck 常数换算、溶剂模型或谱形假设。

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open scoped BigOperators

/-! ## B1: numerical decoding of energies as wavenumbers -/

/-- 【中文】桥前提 B1 的数值解码约定：能量差与波数在同一相干数值单位下由
同一个实数表示（Lean 中的恒等映射），因此不做任何单位换算。
[English] Bridge premise B1, the numerical decoding convention: an energy gap
and a wavenumber are represented by the same real number in one coherent
numerical unit (the identity map in Lean), so no unit conversion is performed. -/
def nuOfEnergy (E : ℝ) : ℝ := E

/-- 【中文】左端模型的两个取值点上的垂直跃迁能量：吸收（$q=0$）与发射
（$q=1$）。[English] The two vertical transition energies of the left model
at its two evaluation points: absorption ($q=0$) and emission ($q=1$). -/
def vertEnergy (lam e00 : ℝ) : Fin 2 → ℝ :=
  ![StokesShift.absorptionEnergy lam e00, StokesShift.emissionEnergy lam e00]

/-- 【中文】桥带的两条谱线波数：解码后的两个垂直跃迁能量。
[English] The two line wavenumbers of the bridged band: the decoded vertical
transition energies. -/
def bridgeNu (lam e00 : ℝ) : Fin 2 → ℝ :=
  fun i => nuOfEnergy (vertEnergy lam e00 i)

/-! ## B2: constant-transition-moment band of the right endpoint -/

/-- 【中文】桥前提 B2（右端 `SB.ConstantTransitionMoment` 的具体实例）：
两条谱线各带相同的带积分贡献 `g`。
[English] Bridge premise B2 (a concrete instance of the right
`SB.ConstantTransitionMoment`): both lines carry the same band-integral
contribution `g`. -/
def bridgeEps (g : ℝ) : Fin 2 → ℝ := fun _ => g

/-- 【中文】把右端卡片公式喂入桥带：右端恒定矩谱形
`SB.constMomentShape (bridgeNu lam e00)` 与桥带积分 `bridgeEps g`。
[English] Feeding the right card formula with the bridged band: the right
constant-moment shape `SB.constMomentShape (bridgeNu lam e00)` and the
bridged band integral `bridgeEps g`. -/
noncomputable def bridgedBandRate (kappa n gl gu g lam e00 : ℝ) : ℝ :=
  SB.bandRate kappa n gl gu (bridgeNu lam e00)
    (SB.constMomentShape (bridgeNu lam e00)) (bridgeEps g)

/-! ## The explicit bridge premise -/

/-- 【中文】**显式桥前提**。主定理 `ChemRelation.Result` 把它作为假设传入；
每一条都在 `report.json` 的 `bridge_premises` 与 `premise_gaps` 中登记：
  * B3（适用区间）：$0<\lambda<e_{00}$，保证解码后的发射波数为正；
  * B4（右端正性）：$\kappa,n,g_l,g_u,g>0$；
  * B1（解码）：桥波数等于解码后的垂直跃迁能量；
  * B2（恒定矩）：`SB.ConstantTransitionMoment (bridgeEps g)`。
其中桥波数正性 `∀ i, 0 < bridgeNu lam e00 i` 也是显式假设，供右端
`SB.strickler_berg_theorem` 的 `hnu` 直接使用。

[English] **Explicit bridge premise**. The main theorem
`ChemRelation.Result` takes it as a hypothesis; each clause is registered in
`bridge_premises` and `premise_gaps` of `report.json`:
  * B3 (regime): $0<\lambda<e_{00}$, so the decoded emission wavenumber is positive;
  * B4 (right positivity): $\kappa,n,g_l,g_u,g>0$;
  * B1 (decoding): the bridged wavenumbers equal the decoded vertical energies;
  * B2 (constant moment): `SB.ConstantTransitionMoment (bridgeEps g)`.
The positivity `∀ i, 0 < bridgeNu lam e00 i` is also an explicit hypothesis,
used directly as the `hnu` of the right `SB.strickler_berg_theorem`. -/
def bridgePremise (lam e00 kappa n gl gu g : ℝ) : Prop :=
  0 < lam ∧
  lam < e00 ∧
  0 < kappa ∧ 0 < n ∧ 0 < gl ∧ 0 < gu ∧ 0 < g ∧
  (∀ i : Fin 2, 0 < bridgeNu lam e00 i) ∧
  (∀ i : Fin 2, bridgeNu lam e00 i = nuOfEnergy (vertEnergy lam e00 i)) ∧
  SB.ConstantTransitionMoment (bridgeEps g)

end ChemRelation
