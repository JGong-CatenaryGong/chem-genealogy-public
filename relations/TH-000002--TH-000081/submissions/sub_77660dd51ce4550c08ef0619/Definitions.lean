/-
关系定义 / Relation definitions.

双方来源 / Sources:
* TH-000002 v3, `sub_c0fddfebb75a0cfd6ee10afa`
* TH-000081 v3, `sub_ee9a99fb4b2682073880545d`

候选交集是二原子单键均匀 Hückel 二聚体。两个原子分属 A/B，唯一键跨组；
其 Hückel 矩阵为 `[[α, β], [β, α]]`，与锥形交叉理论的二态矩阵逐项相同。
The candidate intersection is the two-atom single-bond uniform Hückel dimer.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open Matrix

/-- 二聚体的 A/B 分划：原子 0 在 A，原子 1 在 B。
The A/B partition of the dimer: atom 0 is in A and atom 1 is in B. -/
def dimerSide : Fin 2 → Bool := ![true, false]

/-- 二聚体的键关系：两个不同原子之间有一条键。
The dimer has one bond, between its two distinct atoms. -/
def dimerBond (i j : Fin 2) : Prop := i ≠ j

/-- 非空二部二聚体框架。A nonempty bipartite dimer framework. -/
def dimerFramework : ALTPT.AlternantFramework (Fin 2) where
  side := dimerSide
  bond := dimerBond
  bondDecidable := by
    intro i j
    unfold dimerBond
    infer_instance
  bond_symm := by
    intro i j h
    exact Ne.symm h
  bond_cross := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [dimerSide, dimerBond]

/-- 显式桥前提：二聚体 Hückel 矩阵通过 `a = d = α`、`b = β` 与二态哈密顿量同一。
Explicit bridge premise: the dimer Hückel matrix is the two-state Hamiltonian
under the symbol identification `a = d = α`, `b = β`. -/
def bridgePremise (α β : ℝ) : Prop :=
  ALTPT.huckelMatrix dimerFramework α β = CI.hamiltonian α β α

/-- 桥前提的显式证明：逐项检查四个矩阵元。
Explicit discharge of the bridge by checking all four matrix entries. -/
theorem dimer_embedding (α β : ℝ) : bridgePremise α β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dimerFramework, ALTPT.huckelMatrix,
      ALTPT.huckelMatrixOf, dimerBond, CI.hamiltonian]

/-- 配对能级的绝对间隔；无需预设 `β` 的符号。
The absolute separation of the paired levels; no sign assumption on `β` is needed. -/
def pairedSeparation (α β : ℝ) : ℝ := |(α + β) - (α - β)|

end ChemRelation
