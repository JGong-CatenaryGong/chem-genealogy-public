/-
  ChemRelation — Definitions.lean
  Relation between TH-000062 "Mulliken Population Analysis" (Mulliken布居分析)
  and TH-000073 "Kohn–Sham Density-Functional Theory" (Kohn–Sham密度泛函理论).

  【中文】本模块定义关系桥 `LCAOBridge`：它把一个有限实 LCAO 的
  `Mulliken.PopulationModel` 与一个 Kohn–Sham 密度联系起来。
  桥的字段显式承载以下桥前提：
  * `chi`：实基函数；`amp`：占据数平方根（`amp_sq`）；
  * `orbital_eq`：右端复轨道是占据加权 LCAO 展开
    $\phi_i(x)=a_i\sum_\mu c_{\mu i}\chi_\mu(x)$；
  * `Λ`：电子数布居泛函，可加、齐次，并在基函数乘积上取重叠矩阵值
    $\Lambda(\chi_\mu\chi_\nu)=S_{\mu\nu}$；
  * `rho_eq`：右端密度闭合 $\rho=\sum_i|\phi_i|^2$（即右端
    `KSDFT.selfConsistent` 的第一分量）。
  `densityContribution μ` 是 Mulliken 分区的基函数贡献
  $\rho_\mu(x)=\chi_\mu(x)\sum_\nu P_{\mu\nu}\chi_\nu(x)$；
  `PopulationStatement` 是主关系陈述的命题形式。

  【English】This module defines the relation bridge `LCAOBridge` between a finite
  real-LCAO `Mulliken.PopulationModel` and a Kohn–Sham density.  Its fields carry
  the bridge premises explicitly:
  * `chi`: real basis functions; `amp`: square roots of the occupations (`amp_sq`);
  * `orbital_eq`: the right complex orbital is the occupation-weighted LCAO expansion
    $\phi_i(x)=a_i\sum_\mu c_{\mu i}\chi_\mu(x)$;
  * `Λ`: the electron-population functional, additive, homogeneous and equal to the
    overlap matrix on basis products, $\Lambda(\chi_\mu\chi_\nu)=S_{\mu\nu}$;
  * `rho_eq`: the right density closure $\rho=\sum_i|\phi_i|^2$ (the first component
    of the right `KSDFT.selfConsistent`).
  `densityContribution μ` is the basis-function contribution of the Mulliken partition,
  $\rho_\mu(x)=\chi_\mu(x)\sum_\nu P_{\mu\nu}\chi_\nu(x)$; `PopulationStatement` is the
  proposition form of the main relation statement.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators
open Finset

namespace ChemRelation

variable {Basis Atom : Type*}
variable [Fintype Basis] [DecidableEq Basis]
variable [Fintype Atom] [DecidableEq Atom]

/-- 【中文】从 Mulliken LCAO 布居模型到 Kohn–Sham 密度的关系桥。
[English] A bridge from a Mulliken LCAO population model to a Kohn–Sham density. -/
structure LCAOBridge {n : ℕ} (M : Mulliken.PopulationModel Basis (Fin n) Atom) where
  /-- 实基函数 / real basis functions. -/
  chi : Basis → KSDFT.Space → ℝ
  /-- 占据数的平方根 / square roots of the occupations. -/
  amp : Fin n → ℝ
  /-- $a_i^2=n_i$ / `amp i ^ 2 = occ i`. -/
  amp_sq : ∀ i, amp i * amp i = M.occ i
  /-- 右端复轨道 / right complex orbitals. -/
  orbital : Fin n → KSDFT.Orbital
  /-- 占据加权 LCAO 展开 / occupation-weighted LCAO expansion. -/
  orbital_eq : ∀ i pos,
    orbital i pos = ((amp i * ∑ μ, M.coeff μ i * chi μ pos : ℝ) : ℂ)
  /-- 电子数布居泛函 / electron-population functional. -/
  Λ : (KSDFT.Space → ℝ) → ℝ
  /-- 可加性 / additivity. -/
  Λ_add : ∀ f g, Λ (fun x => f x + g x) = Λ f + Λ g
  /-- 齐次性 / homogeneity. -/
  Λ_smul : ∀ (a : ℝ) f, Λ (fun x => a * f x) = a * Λ f
  /-- 重叠矩阵解码 $\Lambda(\chi_\mu\chi_\nu)=S_{\mu\nu}$ / overlap decoding. -/
  Λ_chi : ∀ μ ν, Λ (fun x => chi μ x * chi ν x) = M.overlap μ ν
  /-- 右端密度 / right density. -/
  rho : KSDFT.Density
  /-- 密度闭合 $\rho=\sum_i|\phi_i|^2$ / density closure. -/
  rho_eq : rho = KSDFT.density orbital

namespace LCAOBridge

variable {n : ℕ} {M : Mulliken.PopulationModel Basis (Fin n) Atom}

/-- 【中文】Mulliken 分区的基函数贡献
$\rho_\mu(x)=\chi_\mu(x)\sum_\nu P_{\mu\nu}\chi_\nu(x)$。
[English] Basis-function contribution of the Mulliken partition,
$\rho_\mu(x)=\chi_\mu(x)\sum_\nu P_{\mu\nu}\chi_\nu(x)$. -/
noncomputable def densityContribution (B : LCAOBridge M) (μ : Basis) : KSDFT.Space → ℝ :=
  fun x => B.chi μ x * ∑ ν, M.densityMatrix μ ν * B.chi ν x

/-- 【中文】主关系陈述的命题形式：Mulliken 总布居是右端密度的基函数分片布居之和，
且与右端电子数一致；同时保留左端原子划分与净电荷恒等式。
[English] Proposition form of the main relation statement: the Mulliken gross
populations are the basis-resolved population-functional pieces of the right
density and agree with the right electron number; the left atom partition and
net-charge identities are retained. -/
def PopulationStatement (B : LCAOBridge M) : Prop :=
  (∀ μ, M.grossPopulationBasis μ = B.Λ (B.densityContribution μ)) ∧
  (∀ x, (∑ μ, B.densityContribution μ x) = B.rho x) ∧
  B.Λ B.rho = M.electronNumber ∧
  (∑ μ, M.grossPopulationBasis μ) = M.electronNumber ∧
  (∑ A, M.atomPopulation A) = M.electronNumber ∧
  (∑ A, M.netCharge A) = M.totalNuclearCharge - M.electronNumber

end LCAOBridge

end ChemRelation
