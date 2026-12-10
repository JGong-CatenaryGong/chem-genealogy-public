/-
  ChemRelation — bridge definitions for the relation between
  TH-000027 "Fluorescence-Phosphorescence" (荧光与磷光) v3 and
  TH-000100 "Strickler–Berg Integrated Absorption–Emission Relation"
  (Strickler–Berg积分吸收-发射关系) v3.

  The relation is a CONDITIONAL COMPOSITION: the right endpoint estimates the
  radiative rate $k_r$ of the fluorescent singlet transition from the integrated
  absorption band and the emission shape, while the left endpoint consumes rate
  constants (it explicitly does not predict them) and computes quantum yields by
  branching.  The bridge identifies the left fluorescence rate constant `kF`
  with the right Strickler–Berg band rate (B1), and reads the right nonradiative
  parameter `knr` as the total nonradiative decay rate of S₁ in the declared
  level scheme, `kISC + kIC` (B2).  Both identifications are physical bridge
  premises, NOT consequences of either accepted interface; they are explicit
  hypotheses of `ChemRelation.bridgePremise` and are registered in
  `bridge_premises` and `premise_gaps` of `report.json`.

  【中文】本关系是条件组合：右端由积分吸收带与发射谱形估计荧光单重态跃迁的
  辐射速率 $k_r$，左端把速率常数作为输入（卡片明确声明不预测速率常数）并按
  分支比计算量子产率。桥把左端荧光速率常数 `kF` 等同于右端 Strickler–Berg
  带速率（B1），并把右端非辐射参数 `knr` 读作所声明能级方案中 S₁ 的总非辐射
  衰变速率 `kISC + kIC`（B2）。两条等同都是物理桥前提，不是任一已接受接口
  的推论；它们是 `ChemRelation.bridgePremise` 的显式假设，并登记在
  `report.json` 的 `bridge_premises` 与 `premise_gaps` 中。

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open scoped BigOperators

/-! ## Symbol mapping: the S₁ nonradiative total and the observed S₁ lifetime -/

/-- 【中文】符号映射（B2 的右端参数选择）：右端 `SB.fluorescenceYield`、
`SB.observedLifetime` 的非辐射参数 `knr` 读作左端能级方案中 S₁ 的全部非辐射
衰变速率 $k_{ISC}+k_{IC}$（左端 A6：$k_{IC}$ 代表 S₁ 全部非辐射衰变，系间窜越
也是 S₁ 的非辐射通道）。这是桥的定义选择，不是左端接口中的声明。
[English] Symbol mapping (the right-parameter choice of B2): the nonradiative
parameter `knr` of the right `SB.fluorescenceYield` and `SB.observedLifetime` is
read as the total nonradiative decay rate of S₁ in the left level scheme,
$k_{ISC}+k_{IC}$ (left A6: $k_{IC}$ collects all nonradiative decay of S₁, and
intersystem crossing is itself a nonradiative channel of S₁). This is a bridge
definition, not a declaration of the left interface. -/
noncomputable def s1NonradiativeRate (L : FluorPhos.LevelScheme) : ℝ := L.kISC + L.kIC

/-- 【中文】桥侧定义：S₁ 的实测寿命 $\tau_{S_1}=(k_F+k_{ISC}+k_{IC})^{-1}$。
左端卡片没有定义寿命；本定义与右端 A6 的实测寿命约定
`SB.observedLifetime kr knr = (kr+knr)⁻¹` 一致，并在 B1/B2 下与之严格相等
（`ChemRelation.s1Lifetime_eq_SB`）。
[English] Bridge-side definition: the observed S₁ lifetime
$\tau_{S_1}=(k_F+k_{ISC}+k_{IC})^{-1}$. The left card defines no lifetime; this
definition matches the right A6 observed-lifetime convention
`SB.observedLifetime kr knr = (kr+knr)⁻¹` and is proved equal to it under B1/B2
(`ChemRelation.s1Lifetime_eq_SB`). -/
noncomputable def s1Lifetime (L : FluorPhos.LevelScheme) : ℝ := (L.s1Total)⁻¹

/-! ## The bridged Strickler–Berg rate -/

/-- 【中文】桥带速率：把右端卡片公式喂入一个有限分量带，谱形固定为恒定
跃迁矩谱形 `SB.constMomentShape nu`（右端 A1），带积分贡献为 `eps`。
在 B1 下它就是左端的荧光速率常数 `L.kF`。
[English] The bridged band rate: the right card formula fed with a
finite-component band whose shape is fixed to the constant-transition-moment
shape `SB.constMomentShape nu` (right A1) and whose band-integral contributions
are `eps`. Under B1 it is exactly the left fluorescence rate constant `L.kF`. -/
noncomputable def bridgedRate {N : ℕ} (kappa n gl gu : ℝ) (nu eps : Fin N → ℝ) : ℝ :=
  SB.bandRate kappa n gl gu nu (SB.constMomentShape nu) eps

/-! ## The explicit bridge premise -/

/-- 【中文】**显式桥前提**。主定理 `ChemRelation.Result` 把它作为假设传入；
每一条都在 `report.json` 的 `bridge_premises` 与 `premise_gaps` 中登记：
  * B1（速率等同）：`L.kF = bridgedRate kappa n gl gu nu eps`，即左端荧光
    速率常数等于右端 Strickler–Berg 带速率（物理等同，两个接口都不推出它）；
  * B2（非辐射等同）：`knr = s1NonradiativeRate L = L.kISC + L.kIC`，即右端
    非辐射参数取为 S₁ 的总非辐射衰变速率；
  * B3（右端适用条件）：$N\ge 1$、$\tilde\nu_i>0$、
    `SB.ConstantTransitionMoment eps`、$\varepsilon_i>0$、
    $\kappa,n,g_l,g_u>0$（继承右端 A1/A2/A4/A7）。
左端 `LevelScheme` 的全部字段（非负速率、$k_F>0$、两个总衰变率为正）由结构
本身携带，不在此重复。

[English] **Explicit bridge premise**. The main theorem `ChemRelation.Result`
takes it as a hypothesis; each clause is registered in `bridge_premises` and
`premise_gaps` of `report.json`:
  * B1 (rate identification): `L.kF = bridgedRate kappa n gl gu nu eps`, the
    left fluorescence rate constant equals the right Strickler–Berg band rate
    (a physical identification derived by neither interface);
  * B2 (nonradiative identification): `knr = s1NonradiativeRate L = L.kISC + L.kIC`,
    the right nonradiative parameter is the total nonradiative decay rate of S₁;
  * B3 (right applicability): $N\ge 1$, $\tilde\nu_i>0$,
    `SB.ConstantTransitionMoment eps`, $\varepsilon_i>0$,
    $\kappa,n,g_l,g_u>0$ (inherited from right A1/A2/A4/A7).
All fields of the left `LevelScheme` (nonnegative rates, $k_F>0$, positive total
decay rates) are carried by the structure itself and are not repeated here. -/
def bridgePremise {N : ℕ} (L : FluorPhos.LevelScheme) (kappa n gl gu knr : ℝ)
    (nu eps : Fin N → ℝ) : Prop :=
  0 < N ∧
  (∀ i, 0 < nu i) ∧
  SB.ConstantTransitionMoment eps ∧
  (∀ i, 0 < eps i) ∧
  0 < kappa ∧ 0 < n ∧ 0 < gl ∧ 0 < gu ∧
  knr = s1NonradiativeRate L ∧
  L.kF = bridgedRate kappa n gl gu nu eps

end ChemRelation
