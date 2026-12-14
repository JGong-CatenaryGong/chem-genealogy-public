/-
  ChemRelation — Statements.lean
  Public statements and boundary lemmas for the relation between TH-000062
  "Mulliken Population Analysis" and TH-000073 "Kohn–Sham Density-Functional Theory".

  【中文】本模块给出关系工件的主声明与边界引理：
  * `Result`：在 `LCAOBridge` 的全部桥前提下，Mulliken 总布居、原子布居
    与净电荷恒等式同右端 Kohn–Sham 密度的电子数一致；并且每个
    Mulliken 基函数布居是右端密度的一个基函数分片的布居；
  * `basisRotation_distinguishes`：同一密度、同一总电子数下，旋转基使
    基函数 0 的 Mulliken 布居从 $1$ 变为 $9/25$，说明逐基函数/逐原子
    布居不是密度的函数；因此关系只在总量层面成立；
  * `Witness_nontrivial`：主声明的非空具体见证。

  【English】This module gives the main declaration and boundary lemmas of the
  relation artifact:
  * `Result`: under all bridge premises of `LCAOBridge`, the Mulliken total and
    atomic populations and the net-charge identity agree with the electron number of
    the right Kohn–Sham density; each Mulliken basis population is the population of
    one basis-resolved piece of the right density;
  * `basisRotation_distinguishes`: for the same density and total electron number, a
    rotated basis changes the Mulliken population of basis function 0 from $1$ to
    $9/25$, so per-basis/per-atom populations are not functions of the density; the
    relation therefore holds at the total level only;
  * `Witness_nontrivial`: a non-empty concrete witness of the main statement.
-/
import Proofs

namespace ChemRelation

variable {Basis Atom : Type*}
variable [Fintype Basis] [DecidableEq Basis]
variable [Fintype Atom] [DecidableEq Atom]

/-- 【中文】**主结果**：在 LCAO 桥下，Mulliken 布居是 Kohn–Sham 密度的
基函数分片布居；总布居、原子布居与净电荷恒等式与右端电子数一致。
[English] **Main result**: under the LCAO bridge, the Mulliken populations are the
basis-resolved populations of the Kohn–Sham density; the total and atomic populations
and the net-charge identity agree with the right electron number. -/
theorem Result {n : ℕ} {M : Mulliken.PopulationModel Basis (Fin n) Atom}
    (B : LCAOBridge M) : LCAOBridge.PopulationStatement B :=
  LCAOBridge.result_core B

/-- 【中文】**总量一致陈述**：右端密度的布居泛函值等于左端 Mulliken 总布居。
[English] **Total-agreement statement**: the population-functional value of the
right density equals the left Mulliken total population. -/
theorem TotalPopulationAgreement {n : ℕ} {M : Mulliken.PopulationModel Basis (Fin n) Atom}
    (B : LCAOBridge M) :
    B.Λ B.rho = ∑ μ, M.grossPopulationBasis μ :=
  LCAOBridge.total_population_agreement B

/-- 【中文】**边界/排除点引理**：旋转基保持 Kohn–Sham 密度与总电子数，
但改变逐基函数 Mulliken 布居；故逐原子电荷不能由密度唯一决定。
[English] **Boundary/exclusion lemma**: a rotated basis preserves the Kohn–Sham
density and total electron number but changes the per-basis Mulliken population;
hence per-atom charges are not uniquely determined by the density. -/
theorem basisRotation_distinguishes :
    Witness.B.rho = Witness.B2.rho ∧
    Witness.M.electronNumber = Witness.M2.electronNumber ∧
    Witness.M.grossPopulationBasis 0 = 1 ∧
    Witness.M2.grossPopulationBasis 0 = 9 / 25 :=
  Witness.basisRotation_values

/-- 【中文】主声明的非空具体见证：总布居为 $1$，基函数布居为 $1$ 与 $0$，
原子布居为 $1$ 与 $0$。
[English] Non-empty concrete witness of the main statement: total population $1$,
basis populations $1$ and $0$, atom populations $1$ and $0$. -/
theorem Witness_nontrivial :
    Witness.B.Λ Witness.B.rho = 1 ∧
    Witness.M.grossPopulationBasis 0 = 1 ∧
    Witness.M.grossPopulationBasis 1 = 0 ∧
    Witness.M.atomPopulation 0 = 1 ∧
    Witness.M.atomPopulation 1 = 0 :=
  Witness.witness_values

end ChemRelation
