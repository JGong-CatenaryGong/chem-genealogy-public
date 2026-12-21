import Definitions
import Statements
import Proofs

/-!
# Octahedral Crystal-Field Splitting and Barycenter Rule
(TH-000267, CFT-OH)

This artifact formalizes the one-electron, ideal-octahedral, point-charge
crystal-field model of the theory card.  The five real d orbitals are indexed
by `DOrbital`; `OrbitalSpace = DOrbital → ℝ` is the five-dimensional real
coefficient space.  The card's subspaces are

* `CFT.T2g = span{d_xy, d_xz, d_yz}` (dimension 3),
* `CFT.Eg = span{d_{z²}, d_{x²−y²}}` (dimension 2),

realized as the ranges of the explicit inclusion maps `CFT.t2gIncl` and
`CFT.egIncl`, and proved equal to those spans by `CFT.T2g_eq_span` and
`CFT.Eg_eq_span`.  The fixed model operator `CFT.octahedralPotential ε_t ε_e`
acts as the scalar `ε_t` on `T2g` and as the scalar `ε_e` on `Eg`; these are
the two invariant eigenspaces asserted by octahedral symmetry, with the
invariance and scalar-action lemmas `CFT.octahedralPotential_mem_T2g`,
`CFT.octahedralPotential_mem_Eg`, `CFT.octahedralPotential_eq_t2g`, and
`CFT.octahedralPotential_eq_eg`.

Let `Δ_o = CFT.splittingParameter ε_t ε_e = ε_e − ε_t > 0` and let `ε_b` be
the common energy in the sphericalized field of the same total ligand charge.
The main theorem is

```
CFT.main_barycenter_splitting :
  ε_t = ε_b − (2/5) Δ_o ∧
  ε_e = ε_b + (3/5) Δ_o ∧
  3 ε_t + 2 ε_e = 5 ε_b ∧
  ε_t < ε_b ∧ ε_b < ε_e
```

under the explicit trace condition
`LinearMap.trace ℝ OrbitalSpace (CFT.octahedralPotential ε_t ε_e) = 5 * ε_b`,
which is the operator-level form of the degeneracy-weighted barycenter
conservation.  The equivalences

* `CFT.barycenterRule_iff_trace` (barycenter rule ↔ trace conservation),
* `CFT.barycenterRule_iff_shifts` (barycenter rule ↔ the two shift formulas),

and the general direct-sum trace theorem
`CFT.trace_eq_of_isCompl_eigenspaces` are also proved.  Concrete witnesses
`CFT.witness_main_instance` (`Δ_o = 1`, `ε_b = 0`) and
`CFT.witness2_main_instance` (`Δ_o = 5`, `ε_b = 9`) show that the hypotheses
are satisfiable.

The artifact is deliberately restricted to the card's one-electron,
spin-independent, ideal-octahedral, point-charge setting.  It does not derive
the eigenspace structure or the barycenter rule from explicit point-charge
integrals (these are explicit model assumptions; see `report.json`), and it
does not assert many-electron term energies, high-spin or low-spin occupation,
covalency, spin-orbit coupling, or distorted and tetrahedral complexes.
Energies are real numbers in joules (J); the unit convention is
`CFT.energyConvention`.

中文摘要：本工件形式化理论卡的单电子、理想八面体、点电荷晶体场模型：
五维实 d 轨道空间、`T_{2g}` 与 `E_g` 子空间、八面体势算符、劈裂参数
`Δ_o = ε_e − ε_t` 以及重心规则 `3 ε_t + 2 ε_e = 5 ε_b`。主定理
`CFT.main_barycenter_splitting` 在显式迹条件 `tr(V_o) = 5 ε_b` 下证明
`ε_t = ε_b − (2/5)Δ_o`、`ε_e = ε_b + (3/5)Δ_o` 以及能级次序。工件不涉及
多电子谱项、高/低自旋占据、共价性、自旋轨道耦合或畸变/四面体配合物。
能级单位均为 J。
-/
