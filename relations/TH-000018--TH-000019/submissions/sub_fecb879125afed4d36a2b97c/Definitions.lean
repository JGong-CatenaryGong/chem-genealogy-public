/-
  ChemRelation — bridge premises and symbol mapping for the relation between
  TH-000018 (Mixed Inhibition, namespace `MIX`) and TH-000019 (Noncompetitive
  Inhibition, namespace `NCOMP`).

  Both endpoints are imported as verbatim interface copies
  (`Proofs/LeftInterface.lean`, `Proofs/RightInterface.lean`).  Every
  declaration name below is either an endpoint declaration or an explicitly
  named `ChemRelation` bridge.  No chemistry is postulated here.

  中文提要：本文件给出 TH-000018（混合抑制，`MIX`）与 TH-000019（非竞争性抑制，
  `NCOMP`）之间关系分析所需的桥前提与符号映射。双方都以逐字接口副本导入
  （`Proofs/LeftInterface.lean`、`Proofs/RightInterface.lean`）；下方每个声明名
  要么是端点声明，要么是显式命名的 `ChemRelation` 桥。此处不公设任何化学内容。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-! ### Symbol mapping: definitional alignments of the two interfaces

The five `*_align` lemmas below are the symbol mapping of this relation
analysis, one per shared interface object.  Each is closed by `rfl`: the two
endpoints independently wrote down the *same* rate-law terms, so the alignment
is definitional and needs no bridge hypothesis.

中文提要：下方五个 `*_align` 引理即本关系分析的符号映射，每个对应一个共享接口
对象；全部由 `rfl` 关闭——两个端点独立写下了*相同*的速率律项，故对齐是定义性
的，不需要桥假设。 -/

/-- Symbol mapping `MIX.rate ↦ NCOMP.mixedRate`: the mixed-inhibition rate law
$v = V S/(\alpha K + \beta S)$ is literally the same term on both sides. -/
theorem mixedLaw_align (V K S α β : ℝ) :
    MIX.rate V K S α β = NCOMP.mixedRate V K S α β := rfl

/-- Symbol mapping `MIX.michaelisMentenRate ↦ NCOMP.mmRate`: the shared
Michaelis–Menten form $v = V_m S/(K_m + S)$ used to define "apparent"
parameters on both sides. -/
theorem mmRate_align (Vm Km S : ℝ) :
    MIX.michaelisMentenRate Vm Km S = NCOMP.mmRate Vm Km S := rfl

/-- Symbol mapping `MIX.apparentVmax ↦ NCOMP.apparentVmax`
($V/\beta$). -/
theorem apparentVmax_align (V β : ℝ) :
    MIX.apparentVmax V β = NCOMP.apparentVmax V β := rfl

/-- Symbol mapping `MIX.apparentKm ↦ NCOMP.apparentKm`
($\alpha K/\beta$). -/
theorem apparentKm_align (K α β : ℝ) :
    MIX.apparentKm K α β = NCOMP.apparentKm K α β := rfl

/-- Symbol mapping `MIX.pureNoncompetitiveRate ↦ NCOMP.noncompetitiveRate`:
the left endpoint's diagonal factor is named `β`, the right endpoint's is named
`α`; after that renaming the two noncompetitive rate forms are the same term
$v = (V/\alpha) S/(K+S)$.  This is the *only* notational mismatch between the
two interfaces. -/
theorem noncompetitiveRate_align (V K S α : ℝ) :
    MIX.pureNoncompetitiveRate V K S α = NCOMP.noncompetitiveRate V K S α := rfl

/-- Symbol mapping of the shared kernel adapter: both endpoints pack the
mixed-inhibition law into `ChemLean.Kernel.RateLaw`, and the two packed
`.rate` fields agree pointwise.  Only the human-readable `convention` strings
differ (`"v"` vs `"v(S)"`), which carries no mathematical content. -/
theorem rateLaw_align (V K α β : ℝ) (S : ℝ) :
    (MIX.rateLaw V K α β).rate S = (NCOMP.mixedRateLaw V K α β).rate S := rfl

/-! ### Bridge premise B0: the diagonal scope restriction

This is the one bridge premise that is *not* discharged definitionally.  It is
copied from the right endpoint's own assumption A2 ("ideal noncompetitive
behaviour is exactly the diagonal specialization $\alpha = \beta$"), which the
left endpoint does not impose.

中文提要：这是唯一不能定义性消解的桥前提，逐字取自右端点自己的假设 A2
（「理想非竞争行为精确编码为对角特化 $\alpha = \beta$」），左端点不施加该限制。 -/

/-- Bridge premise **B0** (diagonal scope restriction, right A2): the
inhibitor's two factors coincide, so the mixed-inhibition law sits on the
diagonal $\alpha = \beta$. -/
abbrev DiagonalScope (α β : ℝ) : Prop := α = β

/-- Unfolding form of `DiagonalScope`, used only for readability. -/
theorem diagonalScope_iff (α β : ℝ) : DiagonalScope α β ↔ α = β := Iff.rfl

end ChemRelation
