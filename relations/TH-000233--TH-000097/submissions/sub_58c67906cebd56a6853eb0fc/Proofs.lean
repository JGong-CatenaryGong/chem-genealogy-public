/-
  Proofs for the relation between TH-000233 (ordered two-exponential
  structural identifiability) and TH-000097 (multiexponential lifetime moments
  and ordering).

  [English] The proofs establish: (i) the right-hand main theorem
  `FLTMOM.fltmom_main` holds at the image of every admissible left parameter
  under the bridge map; (ii) the left ordering `λ_f > λ_s > 0` with positive
  amplitudes forces strict right-hand moment ordering `τ_A < τ_I`, so the right
  equality branch is excluded on the left class; (iii) left identifiability
  transfers to the right-hand moment invariants: two admissible left
  representations with the same complete trace are equal and hence have equal
  `τ_A`, `τ_I`.

  [中文] 证明建立：(i) 右工件主定理 `FLTMOM.fltmom_main` 在每个可容许左参数经桥
  映射的像上成立；(ii) 左工件的有序速率 `λ_f > λ_s > 0` 与正振幅迫使右工件的
  矩严格有序 `τ_A < τ_I`，所以右工件的等号分支在左模型类上被排除；(iii) 左工件
  的可识别性传递到右工件的矩不变量：同一完整轨迹的两个可容许左表示相同，因而
  具有相同的 `τ_A`、`τ_I`。
-/
import Definitions

namespace ChemRelation

open DECAYID

noncomputable section

/-- The right-hand main theorem holds at the image of every admissible left
representation.

  右工件主定理在每个可容许左表示的像上成立。 -/
theorem toDecay_right_main (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    FLTMOM.LifetimeMomentsStatement (toDecay p hp) :=
  FLTMOM.fltmom_main (toDecay p hp)

/-- The left ordered two-exponential hypotheses force the strict right-hand
moment ordering `τ_A < τ_I`.

  左有序双指数假设迫使右工件的矩严格有序 `τ_A < τ_I`。 -/
theorem toDecay_strict (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    (toDecay p hp).tauA < (toDecay p hp).tauI := by
  have hle : (toDecay p hp).tauA ≤ (toDecay p hp).tauI :=
    (toDecay p hp).tauA_le_tauI
  have hne : (toDecay p hp).tauI ≠ (toDecay p hp).tauA := by
    intro heq
    exact toDecay_not_uniform p hp
      ((toDecay p hp).tauI_eq_tauA_iff_uniform.mp heq)
  exact lt_of_le_of_ne hle (Ne.symm hne)

/-- Left identifiability transfers to the right-hand moments.  If two admissible
left representations agree on the complete trace, then they are equal and the
mapped right-hand `τ_A`, `τ_I` coincide.

  左可识别性传递到右工件的矩。若两个可容许左表示在完整轨迹上相同，则它们相等，
  且映射后的右工件 `τ_A`、`τ_I` 相同。 -/
theorem identifiability_transfer (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p)
    (q : DECAYID.TwoExp) (hq : DECAYID.Admissible q) (htr : traceAgreement p q) :
    p = q ∧ mapTauA q hq = mapTauA p hp ∧ mapTauI q hq = mapTauI p hp := by
  have hpq : p = q := DECAYID.main_uniqueness hp hq htr
  subst hpq
  refine ⟨rfl, ?_, ?_⟩
  · simp [mapTauA_eq]
  · simp [mapTauI_eq]

/-- Proof body of the main relation declaration.  It combines the trace bridge,
the right-hand main theorem at the image, the strict moment ordering, the
closed forms of the mapped moments, and the left-to-right identifiability
transfer.

  主关系声明的证明主体。它组合轨迹桥、像上的右工件主定理、严格矩次序、映射矩的
  闭式，以及左到右的可识别性传递。 -/
theorem result (p : DECAYID.TwoExp) (hp : DECAYID.Admissible p) :
    (∀ t : ℝ, (toDecay p hp).intensity t = DECAYID.trace p t) ∧
    FLTMOM.LifetimeMomentsStatement (toDecay p hp) ∧
    ((toDecay p hp).tauA < (toDecay p hp).tauI ∧
      ¬ (toDecay p hp).UniformLifetime) ∧
    (mapTauA p hp = (p.af * (1 / p.lf) + p.as * (1 / p.ls)) / (p.af + p.as)) ∧
    (mapTauI p hp =
      (p.af * (1 / p.lf) ^ 2 + p.as * (1 / p.ls) ^ 2) /
        (p.af * (1 / p.lf) + p.as * (1 / p.ls))) ∧
    (∀ (q : DECAYID.TwoExp), ∀ hq : DECAYID.Admissible q,
      traceAgreement p q →
        p = q ∧ mapTauA q hq = mapTauA p hp ∧ mapTauI q hq = mapTauI p hp) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact toDecay_intensity_point p hp
  · exact toDecay_right_main p hp
  · exact ⟨toDecay_strict p hp, toDecay_not_uniform p hp⟩
  · exact mapTauA_eq p hp
  · exact mapTauI_eq p hp
  · intro q hq htr
    exact identifiability_transfer p hp q hq htr

end

end ChemRelation
