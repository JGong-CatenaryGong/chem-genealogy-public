/-
  ChemLean.AIES — Aggregation Structure to Accessible-Configuration Confinement
  Theory card TH-000252, version 1.

  【中文】本工件形式化理论卡 TH-000252。主定理
  `ChemLean.AIES.barrier_sol_le_agg` 表明：若
  $F_0,U_{sol},U_{agg}:Q\to\mathbb R$ 取共同能量单位、
  $F_s=F_0+U_s$、$U_{sol}\le U_{agg}$ 逐点成立，则
  * $F_{sol}\le F_{agg}$ 逐点成立；
  * 对每个截断 $E$，$D_{agg}(E)\subseteq D_{sol}(E)$；
  * 在相关非空下确界有限的条件下，扩展势垒满足
    $B_{sol}(E)\le B_{agg}(E)$。
  当 $D_s(E)\cap C=\varnothing$ 时，扩展势垒按约定取 $+\infty$。

  **未声称**：严格势垒升高 $B_{sol}(E)<B_{agg}(E)$；真实聚集总会排序势能、
  约束运动或增强发光；摩擦、电子耦合、新发光物种或实验量子产率变化。
  这些均在卡片范围之外。

  [English] This artifact formalizes theory card TH-000252. The primary theorem
  `ChemLean.AIES.barrier_sol_le_agg` states that if
  $F_0,U_{sol},U_{agg}:Q\to\mathbb R$ use one common energy unit,
  $F_s=F_0+U_s$, and $U_{sol}\le U_{agg}$ pointwise, then
  * $F_{sol}\le F_{agg}$ pointwise;
  * for every cutoff $E$, $D_{agg}(E)\subseteq D_{sol}(E)$;
  * under the finiteness of the relevant nonempty infima, the extended barriers
    satisfy $B_{sol}(E)\le B_{agg}(E)$.
  When $D_s(E)\cap C=\varnothing$, the barrier convention is $+\infty$.

  **Not claimed:** strict barrier increase $B_{sol}(E)<B_{agg}(E)$; that real
  aggregation always orders potentials, confines motion, or enhances emission;
  friction, electronic coupling, new emissive species, or experimental
  quantum-yield changes. These lie outside the card's scope.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Statements
