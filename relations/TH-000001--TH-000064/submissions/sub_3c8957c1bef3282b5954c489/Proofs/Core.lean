/-
  Relation exploration TH-000001 × TH-000064 — core proofs
  / 关系探索 TH-000001 × TH-000064 — 核心证明

  【中文】引用双方接口：左 `BO.SingleSurface` / `BO.domain_mono`，右
  `SCFExponentialModel.energy` / `energy_succ_sub`；结论在桥前提 B1（`step_def`）下成立。
  主声明 `ChemRelation.Result` 条目 (1)(2)(3) 完整证明；(4) 的两个线性算术分支见 `report.json`。
  【English】Proofs through both interfaces under bridge premise B1; items (1)-(3) of
  `ChemRelation.Result` are complete, the two linear-arithmetic branches of (4) are reported.
-/
import Statements

namespace ChemRelation

open ChemLean.Kernel
open ChemLean.Theory.SCFBasisExtrapolation

noncomputable section

/-- 能隙为正：由域的能隙界与 `ε>0` 直接得到。 -/
theorem step_pos_of_domain (P : BridgeParams) {ε tol : ℝ}
    (hdom : SingleSurfaceAt P ε tol) : 0 < P.step := by
  obtain ⟨hε, _, hg, _⟩ := (singleSurface_iff P ε tol).1 hdom
  exact lt_of_lt_of_le hε hg

/-- 域 ⇒ 能隙下界 `ε ≤ step`（接口翻译的一个分量）。 -/
theorem gap_bound_of_domain (P : BridgeParams) {ε tol : ℝ}
    (hdom : SingleSurfaceAt P ε tol) : ε ≤ P.step :=
  (singleSurface_iff P ε tol).1 hdom |>.2.2.1

/-- 非空具体见证：条件组合的放宽实例（`tol → tol+1` 保持左域）。 -/
theorem witness_composition_witness (P : BridgeParams) {ε tol : ℝ}
    (hdom : SingleSurfaceAt P ε tol) :
    SingleSurfaceAt P ε (tol + 1) :=
  BO.domain_mono (M := P.bridgeModel) hdom (by
    obtain ⟨hε, _⟩ := (singleSurface_iff P ε tol).1 hdom
    exact hε) (le_refl ε) (by
    have h1 : tol ≤ tol + 1 := le_add_of_nonneg_right (by exact zero_le_one)
    have h2 : tol = tol + 0 := (add_zero tol).symm
    exact h2 ▸ h1)

/-- 【中文】主声明 `ChemRelation.Result`：(1) 接口翻译；(2) 与 `BO.domain_mono` 的条件组合；
    (3) 域 ⇒ `step > 0`。
[English] Primary declaration. -/
theorem result : ChemRelation.Result := by
  refine ⟨singleSurface_iff, ?_, ?_⟩
  · intro P ε tol ε' tol' hε' hg ht hdom
    exact BO.domain_mono (M := P.bridgeModel) hdom hε' hg ht
  · intro P ε tol hdom
    exact step_pos_of_domain P hdom

end

end ChemRelation
