import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace HMOSPEC

def chainAngle {N : ℕ} (j : Fin N) : ℝ :=
  ((j.val : ℝ) + 1) * Real.pi / ((N : ℝ) + 1)

def chainEnergy (α β : ℝ) {N : ℕ} (j : Fin N) : ℝ :=
  α + 2 * β * Real.cos (chainAngle j)

def chainCoeff {N : ℕ} (j r : Fin N) : ℝ :=
  Real.sqrt (2 / ((N : ℝ) + 1)) * Real.sin (((r.val : ℝ) + 1) * chainAngle j)

def chainH (α β : ℝ) {N : ℕ} (c : Fin N → ℝ) (r : Fin N) : ℝ :=
  α * c r + β * ((if h : 0 < r.val then c ⟨r.val - 1, by omega⟩ else 0) +
    (if h : r.val + 1 < N then c ⟨r.val + 1, h⟩ else 0))

private theorem chainAngle_end {N : ℕ} (j : Fin N) :
    ((N : ℝ) + 1) * chainAngle j = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
  unfold chainAngle
  push_cast
  field_simp

theorem chain_eigen {N : ℕ} (α β : ℝ) (j r : Fin N) :
    chainH α β (chainCoeff j) r = chainEnergy α β j * chainCoeff j r := by
  let t := chainAngle j
  let a := Real.sqrt (2 / ((N : ℝ) + 1))
  have left : (if h : 0 < r.val then chainCoeff j ⟨r.val - 1, by omega⟩ else 0) =
      a * Real.sin ((r.val : ℝ) * t) := by
    split_ifs with h
    · simp [chainCoeff, a, t, Nat.cast_sub (show 1 ≤ r.val by omega)]
    · simp [show r.val = 0 by omega]
  have right : (if h : r.val + 1 < N then chainCoeff j ⟨r.val + 1, h⟩ else 0) =
      a * Real.sin ((((r.val : ℝ) + 1) + 1) * t) := by
    split_ifs with h
    · simp [chainCoeff, a, t]
    · have hr : (r.val : ℝ) + 1 = N := by exact_mod_cast (show r.val + 1 = N by omega)
      rw [hr, show ((N : ℝ) + 1) * t = _ from chainAngle_end j, Real.sin_nat_mul_pi]
      simp
  unfold chainH
  rw [left, right]
  change α * (a * Real.sin (((r.val : ℝ) + 1) * t)) + _ =
    (α + 2 * β * Real.cos t) * (a * Real.sin (((r.val : ℝ) + 1) * t))
  rw [show (r.val : ℝ) * t = ((r.val : ℝ) + 1) * t - t by ring,
    show (((r.val : ℝ) + 1) + 1) * t = ((r.val : ℝ) + 1) * t + t by ring,
    Real.sin_add, Real.sin_sub]
  ring

private theorem chainAngle_mem {N : ℕ} (j : Fin N) :
    0 < chainAngle j ∧ chainAngle j < Real.pi := by
  unfold chainAngle
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity)).2
    rw [mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ j.isLt) Real.pi_pos

theorem chain_nonzero {N : ℕ} (j : Fin N) : chainCoeff j ≠ 0 := by
  let r : Fin N := ⟨0, by have := j.isLt; omega⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi (chainAngle_mem j).1 (chainAngle_mem j).2
  have hp : 0 < chainCoeff j r := by
    simpa [chainCoeff, r] using
      (mul_pos (Real.sqrt_pos.2 (show 0 < 2 / ((N : ℝ) + 1) by positivity)) hs)
  intro h
  exact hp.ne' (congrFun h r)

private theorem chain_cos_sum (n : ℕ) (t : ℝ) :
    (2 * Real.sin t) * ∑ i ∈ Finset.range n, Real.cos (2 * (((i : ℝ) + 1) * t)) =
    Real.sin ((2 * (n : ℝ) + 1) * t) - Real.sin t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    let x := 2 * (((n : ℝ) + 1) * t)
    rw [show (2 * (n : ℝ) + 1) * t = x - t by dsimp [x]; ring,
      show (2 * ((n : ℝ) + 1) + 1) * t = x + t by dsimp [x]; ring,
      Real.sin_add, Real.sin_sub]
    dsimp [x]
    ring

theorem chain_normalized {N : ℕ} (j : Fin N) :
    ∑ r : Fin N, chainCoeff j r ^ 2 = 1 := by
  let t := chainAngle j
  have hs := Real.sin_pos_of_pos_of_lt_pi (chainAngle_mem j).1 (chainAngle_mem j).2
  have hm := chain_cos_sum N t
  have he : (2 * (N : ℝ) + 1) * t = ((j.val + 1 : ℕ) : ℝ) * (2 * Real.pi) - t := by
    have h : ((N : ℝ) + 1) * t = _ := chainAngle_end j
    linear_combination 2 * h
  rw [he, Real.sin_nat_mul_two_pi_sub] at hm
  have hc : ∑ i ∈ Finset.range N, Real.cos (2 * (((i : ℝ) + 1) * t)) = -1 := by
    apply (mul_left_cancel₀ (show 2 * Real.sin t ≠ 0 from mul_ne_zero (by norm_num) hs.ne'))
    linarith
  have hsq : ∑ i ∈ Finset.range N, Real.sin (((i : ℝ) + 1) * t) ^ 2 = ((N : ℝ) + 1) / 2 := by
    simp_rw [Real.sin_sq_eq_half_sub, div_eq_mul_inv, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hc]
    simp
    ring
  simp only [chainCoeff, mul_pow, Real.sq_sqrt (show 0 ≤ 2 / ((N : ℝ) + 1) by positivity),
    ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.sin (((i : ℝ) + 1) * t) ^ 2), hsq]
  field_simp
def chainOperator (α β : ℝ) (N : ℕ) : Module.End ℝ (Fin N → ℝ) where
  toFun := chainH α β
  map_add' f g := by
    funext r
    dsimp [chainH]
    split_ifs <;> ring
  map_smul' c f := by
    funext r
    dsimp [chainH]
    split_ifs <;> ring

theorem chain_hasEigenvector {N : ℕ} (α β : ℝ) (j : Fin N) :
    (chainOperator α β N).HasEigenvector (chainEnergy α β j) (chainCoeff j) :=
  by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, chain_nonzero j⟩
  funext r
  exact chain_eigen α β j r

theorem chain_independent (N : ℕ) :
    LinearIndependent ℝ (chainCoeff (N := N)) := by
  apply (chainOperator 0 1 N).eigenvectors_linearIndependent' (chainEnergy 0 1) _ _ (chain_hasEigenvector 0 1)
  intro j k h
  have hc : Real.cos (chainAngle j) = Real.cos (chainAngle k) := by
    simpa [chainEnergy] using h
  have hd := Real.strictAntiOn_cos.injOn
    (show chainAngle j ∈ Set.Icc 0 Real.pi from ⟨(chainAngle_mem j).1.le, (chainAngle_mem j).2.le⟩)
    (show chainAngle k ∈ Set.Icc 0 Real.pi from ⟨(chainAngle_mem k).1.le, (chainAngle_mem k).2.le⟩) hc
  unfold chainAngle at hd
  have he := (div_left_inj₀ (show (N : ℝ) + 1 ≠ 0 by positivity)).1 hd
  apply Fin.ext
  exact_mod_cast (show (j.val : ℝ) = k.val by nlinarith [Real.pi_pos])

theorem chain_spans (N : ℕ) :
    Submodule.span ℝ (Set.range (chainCoeff (N := N))) = ⊤ :=
  (chain_independent N).span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_pi])
end HMOSPEC



