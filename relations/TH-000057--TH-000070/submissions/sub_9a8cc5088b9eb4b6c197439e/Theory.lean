/-
  ChemLean relation task — entry module.

  LEFT  endpoint: TH-000057 v3 — Koopmans' theorem, frozen-orbital Hartree–Fock
                  estimate (`Koopmans.koopmans_ionization`, exact ionization
                  split `Koopmans.exactIonizationEnergy_eq`).
  RIGHT endpoint: TH-000070 v3 — cubic correlation-energy basis-set
                  extrapolation (`CORRCBS.cubicCorrelationExtrapolation`).

  Relation verdict: `conditionalComposition`.

  【中文】两侧接口没有共同的原始符号，唯一可对齐的对象是**中性分子的电子相关
  修正**：左端把它记为 $\Delta C=E_{HF}-E_{exact}$，右端把它（取相反符号）写成随
  基数 $n$ 的三次反幂序列 $E_n^{corr}=E_\infty^{corr}+An^{-3}$。桥前提
  `ChemRelation.CBSCorrelationBridge` 把两侧识别为同一序列的两点，并要求其公共
  极限恰为左端基准的相关修正。

  在这个候选空间内可严格证明的条件组合是：
  $$I_{exact}=-\varepsilon_k+\Delta R+\frac{n^{3}c_n-(n-1)^{3}c_{n-1}}{n^{3}-(n-1)^{3}}.$$
  左端 `Koopmans.exactIonizationEnergy_eq` 已把 $I_{exact}$ 精确分解为
  $-\varepsilon_k+\Delta R+\Delta C$；右端
  `CORRCBS.cubicExtrapolate_eq_of_model` 在三点反幂两点模型下把 $\Delta C$ 由其相邻
  基数的两个值唯一确定；两者组合后，$I_{exact}$ 中不再残留未知的 $\Delta C$。
  `ChemRelation.UniquenessStatement` 说明该外推值被模型唯一强制，
  `ChemRelation.DefectStatement` 给出模型失效时组合误差的精确表达，
  `ChemRelation.ModelIndispensableStatement` 用同一基准上的零序列说明桥前提
  不可去掉。

  【English】The two interfaces share no primitive symbol; the only alignable
  object is the **neutral-molecule electron-correlation correction**: the left
  records it as $\Delta C=E_{HF}-E_{exact}$, the right (with the opposite sign)
  as the inverse-cubic sequence $E_n^{corr}=E_\infty^{corr}+An^{-3}$ in the
  cardinal number $n$. The bridge premise `ChemRelation.CBSCorrelationBridge`
  identifies the two as two points of one sequence and requires its common limit
  to be exactly the left benchmark's correlation correction.

  Inside that candidate space the strictly provable conditional composition is
  $$I_{exact}=-\varepsilon_k+\Delta R+\frac{n^{3}c_n-(n-1)^{3}c_{n-1}}{n^{3}-(n-1)^{3}}.$$
  The left `Koopmans.exactIonizationEnergy_eq` already splits $I_{exact}$ exactly
  into $-\varepsilon_k+\Delta R+\Delta C$; the right
  `CORRCBS.cubicExtrapolate_eq_of_model` determines $\Delta C$ uniquely from two
  successive cardinal values under the inverse-cubic two-point model; composed,
  no unknown $\Delta C$ remains in $I_{exact}$. `ChemRelation.UniquenessStatement`
  shows the extrapolated value is forced by the model,
  `ChemRelation.DefectStatement` gives the exact error of the composition when the
  model fails, and `ChemRelation.ModelIndispensableStatement` shows with a
  vanishing sequence on the same benchmark that the bridge premise cannot be
  dropped.

  Primary declaration: `ChemRelation.Result` (proved in `Proofs.lean`).
-/
import Statements
import Proofs
