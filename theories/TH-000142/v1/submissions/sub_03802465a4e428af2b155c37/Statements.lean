/-
  TH-000142 — Reciprocal Lattice and the Laue Diffraction Condition (RECIP)

  Statements module: card-level results.

  The capstones keep every side condition visible.  In particular, `G` is
  required to be a reciprocal-lattice vector, `G ≠ 0` is required for the
  interplanar spacing, and the elastic/Bragg data are carried by the exported
  fields of `ElasticScattering` and `BraggAngle`.

  理论卡编号 TH-000142 —— 倒易点阵与 Laue 衍射条件（RECIP），陈述模块：
  卡片级结果。

  各收尾定理保留全部侧条件。特别地，`G` 必须是倒易点阵矢量；定义面间距
  要求 `G ≠ 0`；弹性散射与 Bragg 角数据由 `ElasticScattering` 和
  `BraggAngle` 的导出字段显式承载。
-/

import Proofs

noncomputable section

namespace RECIP

/-- Card-level reciprocal-basis duality `a_i · b_j = 2π δ_ij`. -/
theorem reciprocal_duality_theorem (C : PrimitiveBasis) (i j : Fin 3) :
    inner ℝ (C.a i) (C.b j) = 2 * Real.pi * (if i = j then 1 else 0) :=
  reciprocal_duality C i j

/-- Card-level Laue phase rule for all lattice and reciprocal vectors. -/
theorem laue_phase_theorem (C : PrimitiveBasis) (h n : Fin 3 → ℤ) :
    phase (reciprocalVector C.a h) (latticeVector C.a n) = 1 :=
  laue_phase C h n

/-- Card-level elastic-scattering norm identities under `q = G`. -/
theorem laue_norm_theorem (C : PrimitiveBasis) (lam : ℝ) (kᵢ k_f G : Vec3)
    (E : ElasticScattering lam kᵢ k_f) (B : BraggAngle kᵢ k_f)
    (hGrec : IsReciprocalVector C.a G) (hL : LaueCondition kᵢ k_f G) :
    ‖G‖ = 2 * ‖kᵢ‖ * Real.sin B.theta ∧
      ‖G‖ = (4 * Real.pi * Real.sin B.theta) / lam :=
  laue_norm_eq lam kᵢ k_f G E B hL

/-- Card-level first-order Bragg condition `λ = 2 d_{hkl} sin θ`. -/
theorem first_order_bragg_theorem (C : PrimitiveBasis) (lam : ℝ) (kᵢ k_f G : Vec3)
    (E : ElasticScattering lam kᵢ k_f) (B : BraggAngle kᵢ k_f)
    (hGrec : IsReciprocalVector C.a G) (hL : LaueCondition kᵢ k_f G) (hG : G ≠ 0) :
    FirstOrderBraggCondition lam (interplanarSpacing G) B.theta :=
  laue_implies_bragg lam kᵢ k_f G E B hL hG

/-- Card-level higher-order Bragg condition for `q = n G`, `n > 0`. -/
theorem higher_order_bragg_theorem (C : PrimitiveBasis) (n : ℕ) (hn : 0 < n)
    (lam : ℝ) (kᵢ k_f G : Vec3) (E : ElasticScattering lam kᵢ k_f)
    (B : BraggAngle kᵢ k_f) (hGrec : IsReciprocalVector C.a G)
    (hL : LaueCondition kᵢ k_f (higherOrderVector G n)) (hG : G ≠ 0) :
    HigherOrderBraggCondition n lam (interplanarSpacing G) B.theta :=
  higher_order_bragg n hn lam kᵢ k_f G E B hL hG

/-- Primary card-level package: reciprocal duality, the Laue phase rule, the
    elastic norm identities, first-order Bragg diffraction, closure under
    integer multiples, and the higher-order Bragg condition. -/
theorem reciprocal_lattice_theorem (C : PrimitiveBasis) (lam : ℝ) (kᵢ k_f G : Vec3)
    (E : ElasticScattering lam kᵢ k_f) (B : BraggAngle kᵢ k_f)
    (hGrec : IsReciprocalVector C.a G) (hL : LaueCondition kᵢ k_f G) (hG : G ≠ 0) :
    (∀ i j : Fin 3,
      inner ℝ (C.a i) (C.b j) = 2 * Real.pi * (if i = j then 1 else 0)) ∧
    (∀ h n : Fin 3 → ℤ,
      phase (reciprocalVector C.a h) (latticeVector C.a n) = 1) ∧
    LaueCondition kᵢ k_f G ∧
    (‖G‖ = 2 * ‖kᵢ‖ * Real.sin B.theta ∧
      ‖G‖ = (4 * Real.pi * Real.sin B.theta) / lam) ∧
    FirstOrderBraggCondition lam (interplanarSpacing G) B.theta ∧
    (∀ n : ℕ, IsReciprocalVector C.a (higherOrderVector G n)) ∧
    (∀ n : ℕ, 0 < n → LaueCondition kᵢ k_f (higherOrderVector G n) →
      HigherOrderBraggCondition n lam (interplanarSpacing G) B.theta) := by
  refine ⟨reciprocal_duality C, laue_phase C, hL,
    laue_norm_eq lam kᵢ k_f G E B hL,
    laue_implies_bragg lam kᵢ k_f G E B hL hG, ?_, ?_⟩
  · intro n
    exact higherOrderVector_isReciprocal C hGrec n
  · intro n hn hLn
    exact higher_order_bragg n hn lam kᵢ k_f G E B hLn hG

end RECIP
