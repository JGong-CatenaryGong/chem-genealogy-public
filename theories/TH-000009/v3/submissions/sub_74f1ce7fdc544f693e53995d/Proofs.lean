/-
  Theory TH-000009 — Marcus Theory (Marcus 反应理论)
  Proof aggregator and card-level corollaries.

  `Proofs.Algebra` contains the real algebra of the two-parabola model.
  This module exposes it as the single `Proofs` import used by
  `Statements`, and adds the card-level statements about the barrierless
  point and the inverted region.

  No new physical premise is introduced here. `barrier_pos_iff` is the
  positive-barrier form of the barrierless criterion; `invertedRegion` is
  the monotonicity corollary of the Marcus quadratic in the inverted
  region; `normalRegion` is the complementary statement below the
  reorganization-energy threshold. Following the card, ΔG° itself is the
  driving-force variable, so the barrierless point is ΔG°=−λ and the
  inverted region is ΔG°<−λ.
-/
import Proofs.Algebra

namespace Marcus

/-- 正活化垒判据（中文）：当 `λ > 0` 时，`0 < ΔG‡ ↔ ΔG° ≠ −λ`。
这是无垒点判据的正值形式。

Positive-barrier criterion: for `λ > 0`, `0 < ΔG‡ ↔ ΔG° ≠ −λ`. This is
the positive form of the barrierless criterion. -/
theorem barrier_pos_iff {lam : ℝ} (hlam : 0 < lam) (dG : ℝ) :
    0 < barrier lam dG ↔ dG ≠ -lam := by
  constructor
  · intro h hz
    rw [hz, barrier_at_neg_lambda hlam] at h
    exact lt_irrefl 0 h
  · intro hne
    unfold barrier
    have hne' : lam + dG ≠ 0 := by
      intro h
      exact hne (by linarith)
    exact div_pos (sq_pos_of_ne_zero hne') (by positivity)

/-- 正常区（中文）：当 `λ > 0` 且 `−λ ≤ ΔG°₁ < ΔG°₂` 时，
`ΔG‡(ΔG°₁) < ΔG‡(ΔG°₂)`。按卡片的用法把 ΔG° 本身视为驱动力：在
ΔG° > −λ 时，驱动力越强（ΔG° 越负）活化自由能越低。

Normal region: for `λ > 0` and `−λ ≤ ΔG°₁ < ΔG°₂`,
`ΔG‡(ΔG°₁) < ΔG‡(ΔG°₂)`. Following the card, ΔG° itself is the
driving-force variable: for ΔG° > −λ, a stronger driving force (a more
negative ΔG°) gives a lower activation free energy. -/
theorem normalRegion {lam dG₁ dG₂ : ℝ} (hlam : 0 < lam)
    (h₁ : -lam ≤ dG₁) (h₂ : dG₁ < dG₂) :
    barrier lam dG₁ < barrier lam dG₂ := by
  exact barrier_strictMonoOn (lam := lam) hlam
    (Set.mem_Ici.mpr h₁) (Set.mem_Ici.mpr (by linarith)) h₂

/-- 反转区（中文）：当 `λ > 0` 且 `ΔG°₁ < ΔG°₂ ≤ −λ` 时，
`ΔG‡(ΔG°₂) < ΔG‡(ΔG°₁)`。按卡片的用法把 ΔG° 本身视为驱动力：超过
−λ 后，驱动力越强（ΔG° 越负）活化自由能反而越大。

Inverted region: for `λ > 0` and `ΔG°₁ < ΔG°₂ ≤ −λ`,
`ΔG‡(ΔG°₂) < ΔG‡(ΔG°₁)`. Following the card, ΔG° itself is the
driving-force variable: beyond −λ, a stronger driving force (a more
negative ΔG°) gives a larger activation free energy. -/
theorem invertedRegion {lam dG₁ dG₂ : ℝ} (hlam : 0 < lam)
    (h₁ : dG₁ < dG₂) (h₂ : dG₂ ≤ -lam) :
    barrier lam dG₂ < barrier lam dG₁ := by
  have hmem₁ : dG₁ ∈ Set.Iic (-lam) := Set.mem_Iic.mpr (by linarith)
  have hmem₂ : dG₂ ∈ Set.Iic (-lam) := Set.mem_Iic.mpr h₂
  exact barrier_strictAntiOn hlam hmem₁ hmem₂ h₁

end Marcus
