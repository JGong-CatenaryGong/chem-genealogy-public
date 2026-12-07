/-
  涨落耗散定理（TH-000004）—— 证明

  中文：证明望远镜求和恒等式 $S_N=\beta C(0)-\beta C(N)$ 及其直接推论——
        $S_N$ 收敛到平台值当且仅当缩放后的关联尾项趋于零。
        主定理不做定义展开，而是经由 `partialSum_eq_plateau_sub_tail` 与常序列收敛的
        代数/拓扑论证完成。

  英文：Proves the telescoping identity $S_N=\beta C(0)-\beta C(N)$ and its direct corollary:
        $S_N$ converges to the plateau value iff the scaled correlation tail tends to zero.
        The main theorem is not a definitional unfolding; it is obtained from
        `partialSum_eq_plateau_sub_tail` plus the algebraic/topological convergence of a
        constant sequence.
-/
import Statements
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Neighborhoods

namespace ChemLean.Theory.FDT

open CorrelationSequence Filter
open scoped Topology

/-- **望远镜求和恒等式**：$S_N = \beta C(0) - \beta C(N)$。
    **Telescoping identity**: $S_N = \beta C(0) - \beta C(N)$. -/
theorem partialSum_eq_plateau_sub_tail (M : CorrelationSequence) :
    partialSum_eq_plateau_sub_tail_statement M := by
  intro N
  unfold partialSum response plateau scaledTail
  have hfun : ∀ n : ℕ, -(M.beta * (M.C (n + 1) - M.C n))
      = M.beta * M.C n - M.beta * M.C (n + 1) := fun n => by ring
  have h := Finset.sum_range_sub (fun n => M.beta * M.C n) N
  calc ∑ n ∈ Finset.range N, -(M.beta * (M.C (n + 1) - M.C n))
      = ∑ n ∈ Finset.range N, (M.beta * M.C n - M.beta * M.C (n + 1)) :=
        Finset.sum_congr rfl (fun n _ => hfun n)
    _ = (M.beta * M.C 0 - M.beta * M.C N) := by
        have := Finset.sum_range_sub' (fun n => M.beta * M.C n) N
        linarith

/-- **主定理**：$S_N\to\beta C(0)$ 当且仅当 $\beta C(N)\to 0$。
    **Main theorem**: $S_N\to\beta C(0)$ iff $\beta C(N)\to 0$. -/
theorem fdt_iff (M : CorrelationSequence) : fdt_iff_statement M := by
  have hid : ∀ N : ℕ, M.partialSum N = M.plateau - M.scaledTail N :=
    partialSum_eq_plateau_sub_tail M
  constructor
  · -- 若部分和收敛到平台值，则尾项 $=\text{平台值}-S_N\to 0$。
    intro h
    have hconst : Tendsto (fun _ : ℕ => M.plateau) atTop (nhds M.plateau) := tendsto_const_nhds
    have htail : Tendsto (fun N : ℕ => M.plateau - M.partialSum N) atTop (nhds (M.plateau - M.plateau)) :=
      hconst.sub h
    have hzero : M.plateau - M.plateau = 0 := sub_self _
    rw [hzero] at htail
    refine htail.congr (fun N => ?_)
    rw [hid N]
    have h' : M.plateau - (M.plateau - M.scaledTail N) = M.scaledTail N := by ring
    exact h'
  · -- 若尾项趋于零，则 $S_N = \text{平台值} - \text{尾项} \to \text{平台值}$。
    intro h
    have hconst : Tendsto (fun _ : ℕ => M.plateau) atTop (nhds M.plateau) := tendsto_const_nhds
    have hsub : Tendsto (fun N : ℕ => M.plateau - M.scaledTail N) atTop (nhds (M.plateau - 0)) :=
      hconst.sub h
    rw [sub_zero] at hsub
    exact hsub.congr (fun N => (hid N).symm)

/-- 主定理与陈述定义一致（接口检查）。
    The main theorem matches its statement definition (interface check). -/
theorem fdt_iff_statement_holds (M : CorrelationSequence) :
    fdt_iff_statement M :=
  fdt_iff M

end ChemLean.Theory.FDT
