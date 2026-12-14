/-
  ChemRelation — the compatibility boundary and exclusion points.

  【中文】相容性边界与排除点。在桥前提 BP-2L（`ChemRelation.bridgePremise`）下：

  1. `ChemRelation.condon_exclusion`（排除点）：若吸收与发射两个构型处的跃迁偶极平方相等
     （BP-CONDON，`ChemRelation.condonDipoleSq`），则 $\lambda=0$，即没有 Stokes 位移。
     因此在卡片假设 $\lambda>0$ 下，BP-2L 与 Condon 近似互斥（`ChemRelation.Exclusion`、
     `ChemRelation.compatibility_boundary`）。
  2. `ChemRelation.dipole_ordering`：当 $0<\lambda<e_{00}$（两个垂直跃迁能量均为正）时，发射构型
     处的偶极平方更大——能隙越小，饱和偶极越大。
  3. `ChemRelation.offset_invariant_shift_rescaled_dipole`：已接受的 Stokes 位移与 $e_{00}$ 无关
     （`StokesShift.stokes_shift_independent_of_e00`），而 TRK 饱和偶极随 $e_{00}$ 重新标定
     （`ChemRelation.offset_dipoles_differ`）：不变的是“能隙 × 偶极平方”，不是偶极本身。
  4. `ChemRelation.zero_dipole_cannot_saturate`：零跃迁偶极（右端工件 `TRK.witness_truncated_fails`
     中仅对角的位置矩阵）不可能饱和。
  5. `ChemRelation.excited_level_cannot_saturate`：BP-2L 只是基态能级上的陈述；在激发能级上，
     二能级表的总振子强度为 $-1$，`TRK.CanonicalCommutator` 对激发能级不可能成立。

  【English】Under the bridge premise BP-2L: a configuration-independent squared transition dipole
  forces $\lambda=0$, so for $\lambda>0$ BP-2L and the Condon approximation exclude each other;
  for $0<\lambda<e_{00}$ the saturated dipole is larger at the smaller gap; the accepted
  $e_{00}$-invariance of the Stokes shift contrasts with the $e_{00}$-rescaling of the saturated
  dipole; a vanishing transition dipole cannot saturate; and BP-2L is a ground-level statement
  only — out of the excited level the two-level total is $-1$.
-/
import Proofs.Composition

open scoped BigOperators

namespace ChemRelation

/-! ### The exclusion point -/

/-- **Exclusion point.** BP-2L at both configurations together with BP-CONDON (equal squared
transition dipoles at absorption and emission) forces $\lambda=0$: there is no Stokes shift.
排除点：两个构型处 BP-2L 成立且偶极平方相等（Condon 近似）时 $\lambda=0$，即 Stokes 位移为零。 -/
theorem condon_exclusion {lam e00 me hbarSq : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hs0 : trkSaturated lam e00 me hbarSq x 0) (hs1 : trkSaturated lam e00 me hbarSq x 1)
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) (hcondon : (x 0 1 0) ^ 2 = (x 1 1 0) ^ 2) : lam = 0 := by
  have h0 := saturated_invariant hs0 hme
  have h1 := saturated_invariant hs1 hme
  rw [hcondon] at h0
  have hx : x 1 1 0 ^ 2 ≠ 0 := pow_ne_zero _ (saturated_dipole_sq hs1 hme hh).2.1
  have h2me : 2 * me ≠ 0 := by
    intro h
    rw [h] at h1
    norm_num at h1
    exact hh h1.symm
  have hsub : (2 * me) * ((electronicGap lam e00 0 - electronicGap lam e00 1) * x 1 1 0 ^ 2) = 0 := by
    have heq := sub_eq_zero_of_eq (h0.trans h1.symm)
    convert heq using 1
    ring
  have hkey : electronicGap lam e00 0 - electronicGap lam e00 1 = 0 := by
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd h h2me
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h hx
  have hzero : StokesShift.stokesShift lam e00 = 0 := by
    show electronicGap lam e00 0 - electronicGap lam e00 1 = 0
    exact hkey
  have h2 := StokesShift.stokes_shift_eq_two_lambda lam e00
  have hlam : 2 * lam = 0 := by linarith [h2, hzero]
  linarith [hlam]

/-- The pointwise form of the exclusion: an identical dipole at the two configurations is a
special case of equal squared dipoles. -/
theorem condon_exclusion_pointwise {lam e00 me hbarSq : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hs0 : trkSaturated lam e00 me hbarSq x 0) (hs1 : trkSaturated lam e00 me hbarSq x 1)
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) (hcondon : x 0 1 0 = x 1 1 0) : lam = 0 :=
  condon_exclusion hs0 hs1 hme hh (by rw [hcondon])

/-- Under the card's $\lambda>0$ the two squared dipoles differ. -/
theorem condon_distinguished {lam e00 me hbarSq : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hs0 : trkSaturated lam e00 me hbarSq x 0) (hs1 : trkSaturated lam e00 me hbarSq x 1)
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) (hlam : 0 < lam) : (x 0 1 0) ^ 2 ≠ (x 1 1 0) ^ 2 := by
  intro h
  have h0 := condon_exclusion hs0 hs1 hme hh h
  linarith [h0]

/-! ### Ordering of the saturated dipoles -/

/-- For $0<\lambda<e_{00}$ both vertical transition energies are positive, and the saturated
squared dipole is larger at the emission configuration, where the gap is smaller:
$|x_{10}(0)|^2/|x_{10}(1)|^2=(e_{00}-\lambda)/(e_{00}+\lambda)$. -/
theorem dipole_ordering {lam e00 me hbarSq : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hs0 : trkSaturated lam e00 me hbarSq x 0) (hs1 : trkSaturated lam e00 me hbarSq x 1)
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) (hlam : 0 < lam) (he : lam < e00) :
    (x 0 1 0) ^ 2 < (x 1 1 0) ^ 2 := by
  have hx0 := (saturated_dipole_sq hs0 hme hh).2.1
  have hg0 : electronicGap lam e00 0 = lam + e00 := StokesShift.absorptionEnergy_eq lam e00
  have hg1 : electronicGap lam e00 1 = e00 - lam := StokesShift.emissionEnergy_eq lam e00
  have hg1pos : 0 < electronicGap lam e00 1 := by rw [hg1]; linarith
  have hsign : 0 < hbarSq / (2 * me) := by
    have h := saturated_gap_mul_dipole hs0 hme
    rw [hg0] at h
    rw [← h]
    exact mul_pos (by linarith) (sq_pos_of_ne_zero hx0)
  have e0 : hbarSq / (2 * me * (lam + e00)) = hbarSq / (2 * me) / (lam + e00) := by rw [div_div]
  have e1 : hbarSq / (2 * me * (e00 - lam)) = hbarSq / (2 * me) / (e00 - lam) := by rw [div_div]
  rw [(saturated_dipole_sq hs0 hme hh).2.2, (saturated_dipole_sq hs1 hme hh).2.2, hg0, hg1, e0, e1]
  have hg1pos' : 0 < e00 - lam := by linarith
  exact div_lt_div_of_pos_left hsign hg1pos' (by linarith)

/-! ### Offset contrast: the left shift is e00-invariant, the saturated dipole is not -/

/-- The accepted Stokes shift does not change with $e_{00}$
(`StokesShift.stokes_shift_independent_of_e00`), while the TRK invariant is the product of
the absorption energy and the squared dipole: the saturated dipole itself is rescaled. -/
theorem offset_invariant_shift_rescaled_dipole {lam e00₁ e00₂ me hbarSq : ℝ}
    {x₁ x₂ : ℝ → Fin 2 → Fin 2 → ℝ}
    (hs1 : trkSaturated lam e00₁ me hbarSq x₁ 0) (hs2 : trkSaturated lam e00₂ me hbarSq x₂ 0)
    (hme : me ≠ 0) :
    StokesShift.stokesShift lam e00₁ = StokesShift.stokesShift lam e00₂ ∧
      StokesShift.absorptionEnergy lam e00₁ * (x₁ 0 1 0) ^ 2
        = StokesShift.absorptionEnergy lam e00₂ * (x₂ 0 1 0) ^ 2 := by
  refine ⟨StokesShift.stokes_shift_independent_of_e00 lam e00₁ e00₂, ?_⟩
  have h1 := saturated_gap_mul_dipole hs1 hme
  have h2 := saturated_gap_mul_dipole hs2 hme
  change electronicGap lam e00₁ 0 * (x₁ 0 1 0) ^ 2 = electronicGap lam e00₂ 0 * (x₂ 0 1 0) ^ 2
  exact h1.trans h2.symm

/-- If two $e_{00}$ values differ, the two saturated dipoles differ, although the accepted
Stokes shift is the same for both. -/
theorem offset_dipoles_differ {lam e00₁ e00₂ me hbarSq : ℝ} {x₁ x₂ : ℝ → Fin 2 → Fin 2 → ℝ}
    (hs1 : trkSaturated lam e00₁ me hbarSq x₁ 0) (hs2 : trkSaturated lam e00₂ me hbarSq x₂ 0)
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) (hne : e00₁ ≠ e00₂) : (x₁ 0 1 0) ^ 2 ≠ (x₂ 0 1 0) ^ 2 := by
  intro h
  have h1 := saturated_gap_mul_dipole hs1 hme
  have h2 := saturated_gap_mul_dipole hs2 hme
  have hg1 : electronicGap lam e00₁ 0 = lam + e00₁ := StokesShift.absorptionEnergy_eq lam e00₁
  have hg2 : electronicGap lam e00₂ 0 = lam + e00₂ := StokesShift.absorptionEnergy_eq lam e00₂
  rw [hg1] at h1
  rw [hg2] at h2
  rw [h] at h1
  have hx : x₂ 0 1 0 ^ 2 ≠ 0 := pow_ne_zero _ (saturated_dipole_sq hs2 hme hh).2.1
  have heq := h1.trans h2.symm
  apply hne
  have hprod : (e00₁ - e00₂) * x₂ 0 1 0 ^ 2 = 0 := by nlinarith [heq]
  rcases mul_eq_zero.mp hprod with h | h
  · linarith [sub_eq_zero.mp h]
  · exact absurd h hx

/-! ### Zero dipole -/

/-- A vanishing transition dipole (a diagonal-only position matrix, the counterexample
`TRK.witness_truncated_fails` of the right artifact) cannot saturate: BP-2L needs a nonzero
off-diagonal dipole. -/
theorem zero_dipole_cannot_saturate {lam e00 me hbarSq q : ℝ} (hme : me ≠ 0) (hh : hbarSq ≠ 0) :
    ¬ trkSaturated lam e00 me hbarSq (fun _ _ _ => 0) q := by
  intro hsat
  exact ((saturated_dipole_sq hsat hme hh).2.1) (by simp)

/-! ### The excited level: BP-2L is a ground-level statement -/

/-- In the two-level table the accepted `TRK.trkSum` out of the excited level is minus the sum
out of the ground level: the only off-diagonal partner of level `1` is level `0`, whose
transition energy has the opposite sign. -/
theorem trkSum_excited_level (me hbarSq lam e00 q : ℝ) (xq : Fin 2 → Fin 2 → ℝ)
    (hx : TRK.HermitianElements xq) :
    TRK.trkSum me hbarSq (energyTable lam e00 q) xq 1
      = -TRK.trkSum me hbarSq (energyTable lam e00 q) xq 0 := by
  have h10 : xq 0 1 = xq 1 0 := hx 1 0
  rw [show TRK.trkSum me hbarSq (energyTable lam e00 q) xq 1
      = ∑ k, TRK.oscillatorStrength me hbarSq (energyTable lam e00 q) xq k 1 from rfl,
    Fin.sum_univ_two, trkSum_two_level, ← energyTable_sub]
  unfold TRK.oscillatorStrength
  rw [h10]
  ring

/-- Under BP-2L at `q` the accepted sum rule holds out of the ground level only: out of the
excited level the two-level total is $-1$, not $1$, so `TRK.CanonicalCommutator` fails for
level `1`. A two-level truncation cannot saturate the sum rule from both of its levels — the
right card's remark that the sum includes the states below `n` is essential.
BP-2L 只是基态能级上的陈述：在激发能级上二能级截断的总振子强度为 $-1$，不可能同时饱和。 -/
theorem excited_level_cannot_saturate {lam e00 me hbarSq q : ℝ} {x : ℝ → Fin 2 → Fin 2 → ℝ}
    (hsat : trkSaturated lam e00 me hbarSq x q) (hx : TRK.HermitianElements (x q))
    (hme : me ≠ 0) (hh : hbarSq ≠ 0) :
    TRK.trkSum me hbarSq (energyTable lam e00 q) (x q) 1 = -1 ∧
      ¬ TRK.CanonicalCommutator me hbarSq (energyTable lam e00 q) (x q) 1 := by
  refine ⟨?_, ?_⟩
  · rw [trkSum_excited_level me hbarSq lam e00 q (x q) hx, saturated_trkSum hsat hme hh]
  · intro h1
    have hsum := TRK.Card.card_trk_sum_rule (me := me) (hbarSq := hbarSq) hme hh h1
    rw [trkSum_excited_level me hbarSq lam e00 q (x q) hx, saturated_trkSum hsat hme hh] at hsum
    norm_num at hsum

/-! ### The compatibility boundary -/

/-- **Compatibility boundary.** No model with $\lambda>0$, $m_e\neq0$, $\hbar^2\neq0$ satisfies
BP-2L at both configurations and has equal squared dipoles there.
相容性边界：不存在 $\lambda>0$、$m_e\neq0$、$\hbar^2\neq0$ 的模型同时满足 BP-2L 与 Condon 近似。 -/
theorem compatibility_boundary : ¬ ∃ (lam e00 me hbarSq : ℝ) (x : ℝ → Fin 2 → Fin 2 → ℝ),
    0 < lam ∧ me ≠ 0 ∧ hbarSq ≠ 0 ∧ trkSaturated lam e00 me hbarSq x 0 ∧
      trkSaturated lam e00 me hbarSq x 1 ∧ (x 0 1 0) ^ 2 = (x 1 1 0) ^ 2 := by
  rintro ⟨lam, e00, me, hbarSq, x, hlam, hme, hh, hs0, hs1, hc⟩
  have h := condon_exclusion hs0 hs1 hme hh hc
  linarith [h]

/-- The compatibility boundary for an identical dipole at the two configurations. -/
theorem compatibility_boundary_pointwise :
    ¬ ∃ (lam e00 me hbarSq : ℝ) (x : ℝ → Fin 2 → Fin 2 → ℝ),
    0 < lam ∧ me ≠ 0 ∧ hbarSq ≠ 0 ∧ trkSaturated lam e00 me hbarSq x 0 ∧
      trkSaturated lam e00 me hbarSq x 1 ∧ x 0 1 0 = x 1 1 0 := by
  rintro ⟨lam, e00, me, hbarSq, x, hlam, hme, hh, hs0, hs1, hc⟩
  have h := condon_exclusion_pointwise hs0 hs1 hme hh hc
  linarith [h]

end ChemRelation
