/-
ChemLean relation package — Definitions layer.

Task: job_beaefcb450f582b0e9bf5de2 (explore_relation).
Left endpoint:  TH-000008  Landau–Zener transition (version 3, namespace `LZ`).
Right endpoint: TH-000156  Canonical commutation relation and Heisenberg
                uncertainty (version 1, namespace `CCR`).

This file records the candidate space, the symbol mapping and the bridge
premises, and proves the one definitional identification on which the whole
relation rests: both accepted artifacts build the reduced Planck constant
`ℏ = h / (2π)` from the *same* shared-kernel `ChemLean.Kernel.PhysicalConstants`
and attach to it the *same* dimension `ChemLean.Kernel.Dimension.action`.

No `import Mathlib`: only the two interface copies and the kernel modules they
already import are used.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.Kernel

/-! ## 1. Bridge premises -/

/-- Identifiers of the bridge premises.  Each one is a statement that is *not*
contained in either accepted artifact alone and is therefore carried explicitly
into `report.json` (`bridge_premises`) and `premise_gaps`. -/
inductive BridgePremiseId
  /-- Both artifacts calibrate `ℏ` from the same kernel `PhysicalConstants`. -/
  | sharedKernelPlanck
  /-- The four-parameter-free two-level arena of `LZ` is the bounded-operator
      arena of `CCR` (ℂ² with Pauli matrices). -/
  | sharedTwoLevelArena
  /-- The `ℏ = h / (2π)` convention is the standard reduced-Planck-constant
      definition and is used identically on both sides. -/
  | reducedPlanckConvention
  /-- The Landau–Zener asymptotic law is an input on the left, not derived. -/
  | lzAsymptoticLawInput
  deriving DecidableEq, Repr

/-- A bridge premise with its provenance and discharge status. -/
structure BridgePremise where
  id : BridgePremiseId
  statement_en : String
  statement_zh : String
  source : String
  status : String
  discharged_by : String
  deriving Repr

/-- The bridge premises used by this relation.  `status` is one of
`hypothesis` (kept as an explicit Lean hypothesis), `definitional` (proved by
unfolding), or `open` (not formalised, reported as a premise gap). -/
def bridgePremises : List BridgePremise :=
  [ { id := .sharedKernelPlanck
      statement_en :=
        "The Landau–Zener model parameter `M.hbar` and the CCR reduced constant \
         `CCR.hbar C` are the same number built from one shared \
         `ChemLean.Kernel.PhysicalConstants` value `C`, i.e. \
         `M.hbar = LZ.hbarOf C` and `(CCR.hbar C).val = C.h / (2 * Real.pi)`."
      statement_zh :=
        "Landau–Zener 模型的参数 `M.hbar` 与 CCR 的约化常数 `CCR.hbar C` 是由同一个共享 \
         `ChemLean.Kernel.PhysicalConstants` 值 `C` 构造的同一个数，即 \
         `M.hbar = LZ.hbarOf C` 且 `(CCR.hbar C).val = C.h / (2 * Real.pi)`。"
      source := "bridge"
      status := "hypothesis"
      discharged_by :=
        "`ChemRelation.SameKernelHbar`; the definitional half is \
         `ChemRelation.shared_hbar`." }
  , { id := .sharedTwoLevelArena
      statement_en :=
        "The implicit two-level Hilbert space of the Landau–Zener card is the \
         bounded-operator arena `CCR.H2 = ℂ²` of the CCR artifact, with the \
         diabatic bias along `σ_z` and the coupling along an off-diagonal Pauli \
         matrix.  Neither accepted artifact states this embedding, so it is a \
         bridge premise and is reported as an open premise gap."
      statement_zh :=
        "Landau–Zener 卡片隐含的二能级 Hilbert 空间就是 CCR 工件的有界算符舞台 \
         `CCR.H2 = ℂ²`，透热偏置沿 `σ_z`、耦合沿某个非对角 Pauli 矩阵。两个已接受工件 \
         都没有陈述这一嵌入，故它是桥前提并登记为开放的 premise gap。"
      source := "bridge"
      status := "open"
      discharged_by := "not discharged (reported in `premise_gaps`)" }
  , { id := .reducedPlanckConvention
      statement_en :=
        "The conversion `ℏ = h / (2π)` is the standard definition of the reduced \
         Planck constant; both artifacts use it verbatim, so it is a convention, \
         not an additional physical assumption."
      statement_zh :=
        "换算 `ℏ = h / (2π)` 是约化普朗克常数的标准定义；两个工件都原样使用它，故它是 \
         约定而非额外物理假设。"
      source := "convention"
      status := "definitional"
      discharged_by := "`ChemRelation.shared_hbar`" }
  , { id := .lzAsymptoticLawInput
      statement_en :=
        "On the left, `P_dia = exp(-Ξ)` is the declared asymptotic law of \
         `LZ.LandauZenerModel.diabaticSurvival` (assumption A5), not a theorem \
         derived from the Schrödinger equation."
      statement_zh :=
        "在左侧，`P_dia = exp(-Ξ)` 是 `LZ.LandauZenerModel.diabaticSurvival` 的声明渐近律 \
         （假设 A5），不是从薛定谔方程推导出的定理。"
      source := "left:sub_609d9e8e9d1268b24f54ea19:G1"
      status := "hypothesis"
      discharged_by := "carried as a definition in `Proofs/LeftInterface.lean`" }
  ]

/-! ## 2. Symbol mapping -/

/-- A left/right symbol pair together with its intended identification. -/
structure SymbolPair where
  left : String
  right : String
  mapping_en : String
  mapping_zh : String
  deriving Repr

/-- The symbols that this relation actually identifies.  Pairs that are only
analogous (e.g. the LZ coupling `V` and the CCR momentum spread) are deliberately
absent. -/
def symbolMapping : List SymbolPair :=
  [ { left := "`LZ.LandauZenerModel.hbar`"
      right := "`CCR.hbar C : Quantity Dimension.action`"
      mapping_en :=
        "Both are `h / (2 * π)` for one shared kernel `PhysicalConstants` `C`; \
         identified numerically by `ChemRelation.shared_hbar`."
      mapping_zh :=
        "两者都是同一个共享 kernel `PhysicalConstants` `C` 的 `h / (2 * π)`；由 \
         `ChemRelation.shared_hbar` 作数值识别。" }
  , { left := "`LZ.LandauZenerModel.hbar_pos : 0 < M.hbar`"
      right := "`CCR.hbar_pos C : 0 < (CCR.hbar C).val`"
      mapping_en :=
        "The same positivity of the same reduced constant; both are used to keep \
         the Landau–Zener exponent and the Heisenberg bound well defined."
      mapping_zh :=
        "同一个约化常数的同一条正性；两侧都用它保证 Landau–Zener 指数与 Heisenberg 下界 \
         有定义。" }
  , { left := "`LZ.hbarDimension = Dimension.action`"
      right := "`CCR.hbar C : Quantity Dimension.action`"
      mapping_en :=
        "Both attach `ℏ` to the kernel dimension `Dimension.action` \
         (`L² M T⁻¹`); the left proves the Landau–Zener exponent dimensionless, \
         the right proves `[x][p]=[ℏ]`."
      mapping_zh :=
        "两者都把 `ℏ` 接到 kernel 量纲 `Dimension.action`（`L² M T⁻¹`）；左侧据此证明 \
         Landau–Zener 指数无量纲，右侧据此证明 `[x][p]=[ℏ]`。" }
  , { left := "`LZ.LandauZenerModel` (two-level system)"
      right := "`CCR.H2 = ℂ²` / `CCR.zOp`, `CCR.yOp`"
      mapping_en :=
        "The only structural analogy: a two-level quantum system.  It is not an \
         identification in either artifact and remains an open bridge premise."
      mapping_zh :=
        "唯一的结构类比：二能级量子体系。它在两个工件中都不是被证明的识别，仍是开放的桥前提。" }
  ]

/-! ## 3. The bridge hypothesis and the definitional identity -/

/-- The explicit bridge hypothesis of the composition theorem: the Landau–Zener
model's `hbar` is the reduced constant built from the kernel constant `C` that
the CCR artifact also uses. -/
def SameKernelHbar (M : LZ.LandauZenerModel) (C : PhysicalConstants) : Prop :=
  M.hbar = LZ.hbarOf C

/-- **Definitional bridge.** The left and right reduced Planck constants built
from the same kernel `PhysicalConstants` are equal.  This is the only identity
that is proved purely definitionally; it is therefore *not* used on its own to
claim any substantive equivalence. -/
theorem shared_hbar (C : PhysicalConstants) :
    LZ.hbarOf C = (CCR.hbar C).val := rfl

/-- The shared constant is positive, combining the left and right positivity
results (`LZ.hbarOf_pos` and `CCR.hbar_pos`). -/
theorem shared_hbar_pos (C : PhysicalConstants) :
    0 < LZ.hbarOf C ∧ 0 < (CCR.hbar C).val :=
  ⟨LZ.hbarOf_pos C, CCR.hbar_pos C⟩

end ChemRelation
