/-
  ChemLean 关系包入口 / Relation-package entry point.

  TH-000027 (Fluorescence–Phosphorescence / 荧光与磷光)
      × TH-000087 (Franck–Condon factors and the Huang–Rhys Poisson distribution /
                   Franck–Condon因子与Huang–Rhys Poisson分布)

  relation_kind : conditionalComposition（条件组合）
  primary_declaration : `ChemRelation.Result`
  module : ChemRelation
  kernel : kernel-1.0.0 / lean-4.36.0-mathlib-v4.36.0（两侧相同，无跨 major 版本问题）
  discipline : relation v2 (bfd5fd7e28faf73fcf2ab945286635b82cefa104305181273e9259749a47bfa0)

  【中文】本包在显式桥前提（`ChemRelation.ComposedScheme.levelYield` 的乘法规则、
  主定理假设 `hb` 的层级无关电子分支、右侧可证的求和定则）下，把左侧的两态动力学
  分支方案与右侧的 Franck–Condon/Huang–Rhys 振动权重组合为同一方案，并严格证明：

  1. `ChemRelation.Result`：振动分辨磷光产率对 $v$ 求和**精确**回到左侧卡片的
     $\Phi_P$；求和后的 $\Phi_P/\Phi_F$ **精确**等于左侧主结论
     $(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$；逐能级产率非负且不超过 $\Phi_P$。
  2. `ChemRelation.Result_mean` / `Result_meanRatio`：谱的一阶矩为 $\Phi_P S$，
     归一化一阶矩恰为右侧的 Huang–Rhys 因子 $S$。
  3. `ChemRelation.Result_collapse`：$\Delta q=0$（$S=0$）时精确退化为单能级方案。
  4. `ChemRelation.Result_distinguishability`：$\Delta q\neq0$ 且 $\Phi_P>0$ 时
     $v=1$ 能级产率严格为正，故在振动分辨观测下可区分，在边缘化后不可区分。
  5. `ChemRelation.Result_exclusion` 与 `ChemRelation.exclusion_witness`：振动权重
     不归一（求和定则失效）时边缘化失败（$1/2\neq1/4$），桥前提不可省略。
  6. `ChemRelation.witness_*`：具体数值见证（$k_F=k_{ISC}=k_P=k_{NR}=1$、$k_{IC}=0$、
     $m=\omega=\Delta q=1$、$h=1$，故 $\Phi_F=1/2$、$\Phi_P=1/4$、$S=\pi$）。

  【English】Under explicit bridge premises (the multiplication rule of
  `ChemRelation.ComposedScheme.levelYield`, the level-independent electronic branching
  hypothesis `hb` of the main theorem, and the right side's proved sum rule) this package
  composes the left two-state kinetic branching scheme with the right Franck–Condon /
  Huang–Rhys vibrational weights into one scheme and proves:

  1. `ChemRelation.Result`: the vibrational-resolved phosphorescence yields sum
     **exactly** back to the left card's $\Phi_P$; the summed $\Phi_P/\Phi_F$ equals
     **exactly** the left main conclusion $(k_{ISC}/k_F)(k_P/(k_P+k_{NR}))$; every level
     yield is nonnegative and bounded by $\Phi_P$.
  2. `ChemRelation.Result_mean` / `Result_meanRatio`: the first moment of the spectrum is
     $\Phi_P S$ and the normalized first moment is exactly the right Huang–Rhys factor
     $S$.
  3. `ChemRelation.Result_collapse`: at $\Delta q=0$ ($S=0$) the scheme collapses exactly
     to the single-level scheme.
  4. `ChemRelation.Result_distinguishability`: for $\Delta q\neq0$ and $\Phi_P>0$ the
     $v=1$ yield is strictly positive, so the schemes are distinguishable at vibrational
     resolution and indistinguishable after marginalization.
  5. `ChemRelation.Result_exclusion` and `ChemRelation.exclusion_witness`: unnormalized
     vibrational weights break the marginal identity ($1/2\neq1/4$), so the bridge
     premises cannot be dropped.
  6. `ChemRelation.witness_*`: concrete numerical witnesses ($k_F=k_{ISC}=k_P=k_{NR}=1$,
     $k_{IC}=0$, $m=\omega=\Delta q=1$, $h=1$, hence $\Phi_F=1/2$, $\Phi_P=1/4$, $S=\pi$).

  审计 / audit：`#print axioms` 显示主声明只依赖 `propext`、`Classical.choice`、
  `Quot.sound`；无 `sorry`/`admit`/自定义 `axiom`/`native_decide`/`unsafe`，
  且未使用 `import Mathlib` 全量导入。
  `#print axioms` shows the main declaration depends only on `propext`,
  `Classical.choice`, `Quot.sound`; there is no `sorry`/`admit`/custom `axiom`/
  `native_decide`/`unsafe`, and no blanket `import Mathlib`.
-/
import Statements
