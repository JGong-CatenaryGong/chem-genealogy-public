import Statements

/-!
# 关系工件：TH-000010 ↔ TH-000236 / Relation artifact

【中文】本工件分析“锥形交叉受限可达机制”（左端 TH-000010，版本 3）与“非 CI 振动弛豫与
Franck–Condon 加权非辐射速率”（右端 TH-000236，版本 1）在声明候选空间内的关系。主声明为
`ChemRelation.Result`。

结论摘要：
* 两侧量子产额映射 `Φ=k_r/(k_r+k_nr)` 逐点相同，且“非辐射速率下降 ⇒ Φ 上升”的单调性结果一致
  （`ChemRelation.yieldCore_resultEquivalence`，无条件）。
* 在显式桥前提 BR2（两个物态上 $A_{nr}\exp(-B_e/(k_BT))=\gamma|V|^2W_e$，共同 $\gamma>0$、$V\ne0$）
  下，左端可达势垒判据 $B_{\mathrm{sol}}<B_{\mathrm{agg}}$ 与右端 Franck–Condon 密度判据
  $W_{\mathrm{agg}}<W_{\mathrm{sol}}$ 互相等价，并且两侧给出同一组非辐射速率与同一个 $\Phi$ 比较
  （`ChemRelation.Result`）。因此，在候选空间内认证的是聚合 → 量子产额比较片段的**条件性结果等价**。
* 桥前提不是任一理论卡的定理；它是本关系分析引入并显式保留的假设。若两个物态使用同一个 $W$，桥前提
  不可能同时成立（`ChemRelation.fixedW_bridge_fails`），所以两套速率律在驱动变量上可区分。本工件不声称
  两套完整理论等价，也不声称 $B_{\mathrm{access}}$ 与 $W$ 是同一物理量。

[English] This artifact analyzes the relation between "Restricted Access to Conical Intersection Mechanism"
(left TH-000010, version 3) and "Non-CI Vibronic Relaxation and Franck–Condon-Weighted Nonradiative Rates"
(right TH-000236, version 1) inside the declared candidate space. The main declaration is
`ChemRelation.Result`.

Summary of the conclusion:
* The quantum-yield maps `Φ=k_r/(k_r+k_nr)` agree pointwise and the monotonicity result "decreasing
  nonradiative rate implies increasing Φ" agrees on both sides
  (`ChemRelation.yieldCore_resultEquivalence`, unconditional).
* Under the explicit bridge premise BR2 ($A_{nr}\exp(-B_e/(k_BT))=\gamma|V|^2W_e$ on the two states, with
  common $\gamma>0$ and $V\ne0$), the left access-barrier criterion $B_{\mathrm{sol}}<B_{\mathrm{agg}}$
  and the right Franck–Condon-density criterion $W_{\mathrm{agg}}<W_{\mathrm{sol}}$ are equivalent, and
  both sides give the same nonradiative rates and the same $\Phi$ comparison
  (`ChemRelation.Result`). Thus the certified relation inside this candidate space is a **conditional
  result equivalence for the aggregation-to-quantum-yield comparison fragment**.
* The bridge is not a theorem of either card; it is introduced and retained explicitly by this relation
  analysis. If the two states used the same $W$, the bridge could not hold simultaneously
  (`ChemRelation.fixedW_bridge_fails`), so the two rate laws are distinguishable in their driving
  variables. This artifact does not claim that the two full theories are equivalent, nor that
  $B_{\mathrm{access}}$ and $W$ are the same physical quantity.
-/
