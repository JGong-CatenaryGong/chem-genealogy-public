/-
  ChemLean 关系包入口 / Relation-package entry point.

  TH-000039 (Stokes Shift / Stokes 位移)
      × TH-000087 (Franck–Condon factors and the Huang–Rhys Poisson distribution /
                   Franck–Condon因子与Huang–Rhys Poisson分布)

  relation_kind : conditionalComposition（条件组合）
  primary_declaration : `ChemRelation.Result`
  module : ChemRelation
  kernel : kernel-1.0.0 / lean-4.36.0-mathlib-v4.36.0（两侧相同，无跨 major 版本问题）
  discipline : relation v2 (bfd5fd7e28faf73fcf2ab945286635b82cefa104305181273e9259749a47bfa0)

  【中文】本包在显式桥前提 B1（`ChemRelation.Bridge.lambda_eq`：左侧 TH-000039 的
  曲率／重组参数 $\lambda$ 与右侧 TH-000087 等频纯位移谐振模型的
  `reorganizationEnergy` 是同一个重组能）下，把左侧的 Stokes 位移定理
  $\Delta E_{\mathrm{Stokes}}=2\lambda$ 与右侧的 Huang–Rhys 因子
  $S=\lambda/(\hbar\omega)$ 及 Poisson 谱矩定理
  $\sum_v vP_v=\sum_v(v-S)^2P_v=S$ 组合起来，严格证明跨侧恒等式

      $\Delta E_{\mathrm{Stokes}}=2\hbar\omega S
        =2\hbar\omega\sum_v vP_v
        =2\hbar\omega\sum_v(v-S)^2P_v$。

  1. `ChemRelation.Result`：上述四条恒等式及 $e_{00}$ 无关性。
  2. `ChemRelation.Result_positivity`：$\Delta q\neq0$ 时 $\lambda$、均值、方差、
     位移全为正（左侧 $0<\lambda$ 假设由右侧正性自动满足）。
  3. `ChemRelation.Result_collapse`：$\Delta q=0$ 时 $\lambda$、均值、方差、位移全为零
     （极限退化）。
  4. `ChemRelation.Result_exclusion`：固定右侧模型，若 $\lambda'\neq\lambda_R$，跨侧
     恒等式失效（桥前提必要性 / 排除点）。
  5. `ChemRelation.witness_*` 与 `ChemRelation.exclusion_witness`：具体数值见证
     （$m=\omega=\Delta q=1$、$h=1$，故 $\lambda_R=1/2$、$S=\pi$、
     $\hbar\omega=1/(2\pi)$、位移 $=1$；$\lambda'=1$ 时 $2\neq1$）。
  6. `ChemRelation.Bridge.rightGround_scaled` / `rightExcited_scaled` /
     `gap_scaled`：两侧势能面在归一化坐标 $x=q/\Delta q$ 下的精确对齐，是 B1 的
     几何依据。

  【English】Under the explicit bridge premise B1 (`ChemRelation.Bridge.lambda_eq`: the
  left TH-000039 curvature/reorganization parameter $\lambda$ and the right TH-000087
  displaced equal-frequency model's `reorganizationEnergy` are the same reorganization
  energy) this package composes the left Stokes-shift theorem
  $\Delta E_{\mathrm{Stokes}}=2\lambda$ with the right Huang–Rhys factor
  $S=\lambda/(\hbar\omega)$ and the Poisson-spectrum moment theorems
  $\sum_v vP_v=\sum_v(v-S)^2P_v=S$, and rigorously proves the cross identity

      $\Delta E_{\mathrm{Stokes}}=2\hbar\omega S
        =2\hbar\omega\sum_v vP_v
        =2\hbar\omega\sum_v(v-S)^2P_v$.

  1. `ChemRelation.Result`: the four identities above plus independence of $e_{00}$.
  2. `ChemRelation.Result_positivity`: for $\Delta q\neq0$, $\lambda$, the mean, the
     variance and the shift are all positive (the left hypothesis $0<\lambda$ follows
     automatically from the right positivity).
  3. `ChemRelation.Result_collapse`: at $\Delta q=0$ all of them vanish (regime limit).
  4. `ChemRelation.Result_exclusion`: with the right model fixed, if
     $\lambda'\neq\lambda_R$ the cross identity fails (necessity of the bridge premise /
     exclusion point).
  5. `ChemRelation.witness_*` and `ChemRelation.exclusion_witness`: concrete numerical
     witnesses ($m=\omega=\Delta q=1$, $h=1$, hence $\lambda_R=1/2$, $S=\pi$,
     $\hbar\omega=1/(2\pi)$, shift $=1$; for $\lambda'=1$ we get $2\neq1$).
  6. `ChemRelation.Bridge.rightGround_scaled` / `rightExcited_scaled` / `gap_scaled`:
     exact alignment of the two sides' potential-energy surfaces in the normalised
     coordinate $x=q/\Delta q$, the geometric basis of B1.

  审计 / audit：主声明与见证只依赖 `propext`、`Classical.choice`、`Quot.sound`
  （`#print axioms` 审计）；无 `sorry`/`admit`/自定义 `axiom`/`native_decide`/`unsafe`，
  且未使用 `import Mathlib` 全量导入。
  The main declarations and witnesses depend only on `propext`, `Classical.choice`,
  `Quot.sound` (`#print axioms`); there is no `sorry`/`admit`/custom `axiom`/
  `native_decide`/`unsafe`, and no blanket `import Mathlib`.
-/
import Statements
