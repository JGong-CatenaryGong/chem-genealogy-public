import Statements

set_option linter.unusedVariables false

/-!
# ChemRelation — proofs
-/

namespace ChemRelation

theorem balance_iff_ratio (a b c d : ℝ) (hc : c ≠ 0) (hb : b ≠ 0) :
    balance a b c d ↔ a / c = d / b := by
  unfold balance
  rw [div_eq_div_iff hc hb]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    rw [h]
    ring

theorem einstein_embedding (g1 g2 B12 B21 : ℝ) :
    Einstein.detailedBalance g1 g2 B12 B21 ↔ balance g1 B12 g2 B21 :=
  Iff.rfl

theorem fano_embedding (D q ε : ℝ) (hD : 0 < D) (hq : q ≠ 0) :
    FANO.profile D q ε = D ^ 2 * (1 + q ^ 2) ↔ fanoStationary q ε := by
  rw [FANO.profile_eq_max_iff D q ε hD hq]
  unfold fanoStationary
  constructor
  · intro h
    rw [h]
    field_simp
  · intro h
    rw [eq_div_iff hq]
    linarith

theorem balance_scale (lam g1 g2 B12 B21 : ℝ) (hlam : lam ≠ 0) :
    balance (lam * g1) (lam * B12) (lam * g2) (lam * B21) ↔ balance g1 B12 g2 B21 := by
  unfold balance
  have h2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have e1 : (lam * g1) * (lam * B12) = lam ^ 2 * (g1 * B12) := by ring
  have e2 : (lam * g2) * (lam * B21) = lam ^ 2 * (g2 * B21) := by ring
  rw [e1, e2]
  constructor
  · intro h
    exact mul_left_cancel₀ h2 h
  · intro h
    rw [h]

theorem fano_scale_obstruction : fanoStationary 1 1 ∧ ¬ fanoStationary (2 * 1) (2 * 1) := by
  constructor
  · unfold fanoStationary
    norm_num
  · unfold fanoStationary
    norm_num

theorem Result : ResultStatement :=
  ⟨balance_iff_ratio, einstein_embedding, fano_embedding, balance_scale, fano_scale_obstruction⟩

theorem Result_proof : ResultStatement := Result

theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Einstein.detailedBalance
    norm_num
  · unfold fanoStationary
    norm_num
  · unfold FANO.profile
    norm_num
  · unfold fanoStationary
    norm_num

end ChemRelation
