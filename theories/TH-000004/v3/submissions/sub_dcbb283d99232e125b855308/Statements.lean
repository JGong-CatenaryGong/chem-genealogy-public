/-
  涨落耗散定理（TH-000004）—— 陈述层

  中文：把 Theory Card 的断言陈述为 `Prop` 值定义（`Statement`），
        每个陈述都有 `Proofs/Main.lean` 中同名定理的证明。
  英文：States the Theory Card's assertion as a `Prop`-valued definition (`Statement`);
        each statement is proved by a theorem of the same name in `Proofs/Main.lean`.
-/
import Definitions

namespace ChemLean.Theory.FDT

open CorrelationSequence

/-! ### 代数恒等式 / Algebraic identity -/

/-- **望远镜求和**：$S_N = \beta\,C(0) - \beta\,C(N)$，即部分和恰等于平台值减去缩放尾项。
    **Telescoping identity**: $S_N = \beta C(0) - \beta C(N)$, i.e. the partial sum equals the
    plateau value minus the scaled tail. -/
def partialSum_eq_plateau_sub_tail_statement (M : CorrelationSequence) : Prop :=
  ∀ N : ℕ, M.partialSum N = M.plateau - M.scaledTail N

/-! ### 卡片主结论 / Card main conclusion -/

/-- **离散涨落耗散定理**：$S_N$ 收敛到平台值 $\beta C(0)$，当且仅当缩放后的关联尾项 $\beta C(N)$
    趋于零。
    **Discrete fluctuation–dissipation theorem**: $S_N$ converges to the plateau value $\beta C(0)$
    if and only if the scaled correlation tail $\beta C(N)$ tends to zero. -/
def fdt_iff_statement (M : CorrelationSequence) : Prop :=
  M.PartSumsConverge ↔ M.ScaledTailVanishes

end ChemLean.Theory.FDT
