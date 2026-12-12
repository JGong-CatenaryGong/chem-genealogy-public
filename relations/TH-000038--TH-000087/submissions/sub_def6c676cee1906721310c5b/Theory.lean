/-
  Bundled form of the Stern–Volmer ⟷ Franck–Condon relation.

  Stern–Volmer ⟷ Franck–Condon 关系的打包形式。
-/
import Proofs

noncomputable section

namespace ChemRelation

/-- 主定理：对任意衰变率、猝灭常数与猝灭剂浓度，Stern–Volmer 直线是
    Poisson 存活比的切线：仿射律、零次权重、一阶界与稀释极限的紧性同时成立。

    Main theorem: for every decay rate, quenching constant and quencher
    concentration the Stern–Volmer line is the tangent of the Poisson survival
    ratio — the affine law, the zeroth weight, the first-order bound and the
    sharpness in the dilute limit hold together. -/
theorem theory_summary (k0 kq q : ℝ) : Result k0 kq q :=
  Result_proof k0 kq q

/-- 组合包：只要 `k₀ ≠ 0`，Stern–Volmer 比值就被 Poisson 存活比从上方控制，
    且只在 `K_SV q = 0` 处取等。

    Composed bundle: whenever `k₀ ≠ 0` the Stern–Volmer ratio is dominated by
    the Poisson survival ratio, with equality exactly at `K_SV q = 0`. -/
theorem composed_bundle (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    SternVolmer.sternVolmerRatio k0 kq q ≤ survivalRatio k0 kq q ∧
      (SternVolmer.sternVolmerRatio k0 kq q = survivalRatio k0 kq q ↔
        SternVolmer.sternVolmerConstant k0 kq * q = 0) := by
  obtain ⟨_, _, hle, hsharp⟩ := Result_proof k0 kq q hk0
  exact ⟨hle, hsharp⟩

end ChemRelation
