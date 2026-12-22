/-
Entry module for the ChemLean relation package between
TH-000209 (FOCK: Fermionic Second Quantization and Fock Algebra, v1) and
TH-000235 (CISEAM: Conical-Intersection Seam Accessibility in a Compact
Confined Domain, v1).

The proved relation is `ChemRelation.conditionalComposition` on the explicit
one-particle sector of the two-mode Fock space: `ChemRelation.Result` (in
`Statements.lean`) transfers CISEAM's static seam-accessibility theorems to the
fermionic one-particle eigenvalue splitting and identifies the CI seam with
one-particle fermionic level degeneracy, under bridge conventions recorded in
`Definitions.lean` (`ChemRelation.bridgePremises`).  Full-model equivalence and
unique recovery of the fermionic Hamiltonian from static gap data are refuted
in `Statements.lean`.  Interface copies are in `Proofs/LeftInterface.lean` and
`Proofs/RightInterface.lean`.

本文件是 TH-000209（费米子第二量子化与 Fock 代数）与 TH-000235（紧致约束域中
锥形交叉缝可达性）的关系包入口。已证关系为单粒子扇区上的条件组合
（`ChemRelation.Result`），边界排除引理与非空具体见证见 `Statements.lean`。
-/
import Definitions
import Proofs
import Statements
