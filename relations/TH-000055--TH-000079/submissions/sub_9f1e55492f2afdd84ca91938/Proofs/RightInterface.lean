/-
  Proofs/RightInterface.lean — source-annotated interface copy of the RIGHT endpoint.

  Endpoint : TH-000079 — Hückel Chain and Ring Spectra / Hückel 链与环的能谱
  version  : 3
  submission_id : sub_02642a0abcf4355ddf745907
  repo_path : theories/TH-000079/v3/submissions/sub_02642a0abcf4355ddf745907
  repo_commit : f32f0aac57bfad5934418383d0088258dd1048b5
  module (original) : Theory ; namespace : `HMOSPEC`
  kernel_release : kernel-1.0.0 ; toolchain : leanprover/lean4:v4.36.0 (mathlib v4.36.0)

  【中文】本文件是右端已接受工件的无修改接口副本。按关系纪律 v2 §3，右端以带来源注释的
  副本进入本关系工件。原工件的模块顺序 `Definitions` → `Proofs.Chain` → `Proofs.Ring` →
  `Statements` 按原顺序拼接；只把各文件指向外部库的 `import` 行提升到文件顶部，指向原工件
  内部模块的 `import` 行随拼接自然消去；所有声明名、签名、证明与注释逐字保留，未作任何改动。

  【English】This file is an unmodified interface copy of the accepted right artifact. Following
  relation discipline v2 section 3, the right endpoint enters this relation artifact as a
  source-annotated copy. The original module order `Definitions` → `Proofs.Chain` → `Proofs.Ring`
  → `Statements` is preserved; only the `import` lines that point at external libraries are hoisted
  to the top of the file, while the imports of the original artifact's own modules disappear
  through the concatenation. Every declaration name, signature, proof and comment is kept verbatim.
-/
import ChemLean.Kernel.Spectral
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar


/-! ##### verbatim copy of Definitions.lean ##### -/
namespace HMOSPEC

private theorem hasLowest {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    ∃ i, ∀ j, e i ≤ e j := by
  obtain ⟨i, _, hi⟩ := Set.exists_min_image Set.univ e Set.finite_univ
    ⟨⟨0, hn⟩, Set.mem_univ _⟩
  exact ⟨i, fun j => hi j (Set.mem_univ _)⟩

noncomputable def finiteLadder {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    ChemLean.Kernel.SpectralModel where
  energy
    | 0 => e (Classical.choose (hasLowest hn e))
    | t + 1 => if h : t < n then e ⟨t, h⟩ else e (Classical.choose (hasLowest hn e))
  ground_le t := by
    cases t with
    | zero => exact le_rfl
    | succ t =>
      dsimp only
      split
      · exact Classical.choose_spec (hasLowest hn e) _
      · exact le_rfl
  convention := ⟨"E", "common energy unit of α and β", "on-site energy α"⟩

theorem ladder_range {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) :
    Set.range (finiteLadder hn e).energy = Set.range e := by
  ext x
  constructor
  · rintro ⟨_ | t, rfl⟩
    · exact ⟨_, rfl⟩
    · simp only [finiteLadder]
      split <;> exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val + 1, by simp [finiteLadder, i.isLt]⟩

end HMOSPEC

/-! ##### verbatim copy of Proofs/Chain.lean ##### -/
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

/-! ##### verbatim copy of Proofs/Ring.lean ##### -/
noncomputable section
namespace HMOSPEC

open Complex
open scoped BigOperators

variable {N : ℕ} [NeZero N]

def ringHamiltonian (α β : ℝ) (v : ZMod N → ℂ) (r : ZMod N) : ℂ :=
  α * v r + β * (v (r + 1) + v (r - 1))

def ringEnergy (α β : ℝ) (k : ZMod N) : ℝ :=
  α + 2 * β * Real.cos (2 * Real.pi * k.val / N)

def ringCoeff (k r : ZMod N) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (k * r)

theorem ringCoeff_formula (k r : ℕ) :
    ringCoeff (k : ZMod N) (r : ZMod N) =
      (Real.sqrt N : ℂ)⁻¹ * Complex.exp (2 * Real.pi * I * k * r / N) := by
  rw [ringCoeff, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  congr 2
  ring

private theorem ring_pair (k : ZMod N) :
    ZMod.stdAddChar k + ZMod.stdAddChar (-k) =
      2 * (Real.cos (2 * Real.pi * k.val / N) : ℂ) := by
  have hphase (t : ℤ) : ZMod.stdAddChar (t : ZMod N) =
      Complex.exp (((2 * Real.pi * (t : ℝ) / N : ℝ) : ℂ) * I) := by
    rw [ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring

  calc
    _ = ZMod.stdAddChar ((k.val : ℤ) : ZMod N) +
        ZMod.stdAddChar ((-(k.val : ℤ) : ℤ) : ZMod N) := by simp
    _ = _ := by
      rw [hphase (k.val : ℤ), hphase (-(k.val : ℤ))]
      simp only [Int.cast_neg, Int.cast_natCast, mul_neg, neg_div, ofReal_neg,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_cos]
      push_cast
      ring

theorem ring_eigen (α β : ℝ) (k r : ZMod N) :
    ringHamiltonian α β (ringCoeff k) r = ringEnergy α β k * ringCoeff k r := by
  simp only [ringHamiltonian, ringCoeff, sub_eq_add_neg, mul_add, mul_one, mul_neg,
    AddChar.map_add_eq_mul]
  rw [ringEnergy]
  push_cast
  have h := ring_pair k
  push_cast at h
  linear_combination (β : ℂ) * (Real.sqrt N : ℂ)⁻¹ * ZMod.stdAddChar (k * r) * h

theorem ring_reflection (α β : ℝ) (k : ZMod N) :
    ringEnergy α β (-k) = ringEnergy α β k := by
  have h := ring_pair (-k)
  rw [neg_neg, add_comm, ring_pair] at h
  exact congrArg (fun c : ℝ => α + 2 * β * c)
    (Complex.ofReal_injective (by linear_combination -(1/2 : ℂ) * h))

theorem ringCoeff_norm (k r : ZMod N) :
    ‖ringCoeff k r‖ = (Real.sqrt N)⁻¹ := by
  simp [ringCoeff, ZMod.stdAddChar_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem ring_normalized (k : ZMod N) : ∑ r : ZMod N, ‖ringCoeff k r‖ ^ 2 = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp [ringCoeff_norm, inv_pow, Real.sq_sqrt, ZMod.card, hN]

theorem ringCoeff_ne_zero (k : ZMod N) : ringCoeff k ≠ 0 := by
  intro h
  have s := ring_normalized k
  simp [h] at s

theorem ring_resolution (r s : ZMod N) :
    ∑ k : ZMod N, ringCoeff k r * ringCoeff k (-s) = if r = s then 1 else 0 := by
  have hchar (t : ZMod N) : ∑ k : ZMod N, ZMod.stdAddChar (t * k) =
      if t = 0 then (N : ℂ) else 0 := by
    split_ifs with ht
    · simp [ht, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)
  have hprod (k : ZMod N) :
      ringCoeff k r * ringCoeff k (-s) =
        (Real.sqrt N : ℂ)⁻¹ ^ 2 * ZMod.stdAddChar ((r - s) * k) := by
    rw [show (r-s)*k = k*r+k*(-s) by ring, AddChar.map_add_eq_mul]
    unfold ringCoeff
    ring
  simp_rw [hprod]
  rw [← Finset.mul_sum, hchar]
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt : (Real.sqrt N : ℂ) ^ 2 = (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  by_cases h : r = s <;> simp [h, sub_eq_zero, inv_pow, hsqrt, hn]

theorem ring_complete (v : ZMod N → ℂ) (r : ZMod N) :
    ∑ k : ZMod N, ringCoeff k r * (∑ s : ZMod N, ringCoeff k (-s) * v s) = v r := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ring_resolution]
  simp

end HMOSPEC

/-! ##### verbatim copy of Statements.lean ##### -/
namespace HMOSPEC

theorem huckel_spectra (n m : ℕ) (α β : ℝ) :
    (∀ j : Fin (n + 1), (chainOperator α β (n + 1)).HasEigenvector
      (chainEnergy α β j) (chainCoeff j) ∧ ∑ r, (chainCoeff j r) ^ 2 = 1) ∧
    Submodule.span ℝ (Set.range (chainCoeff (N := n + 1))) = ⊤ ∧
    (∀ k : ZMod (m + 3), (∀ r, ringHamiltonian α β (ringCoeff k) r =
      ringEnergy α β k * ringCoeff k r) ∧ (∑ r, ‖ringCoeff k r‖ ^ 2 = 1) ∧
      ringEnergy α β (-k) = ringEnergy α β k) ∧
    (∀ (v : ZMod (m + 3) → ℂ) r, ∑ k, ringCoeff k r *
      (∑ s, ringCoeff k (-s) * v s) = v r) := by
  exact ⟨fun j => ⟨chain_hasEigenvector α β j, chain_normalized j⟩, chain_spans _,
    fun k => ⟨ring_eigen α β k, ring_normalized k, ring_reflection α β k⟩, ring_complete⟩

theorem kernel_spectral_ranges (n m : ℕ) (α β : ℝ) :
    Set.range (finiteLadder (Nat.zero_lt_succ n) (chainEnergy α β)).energy =
      Set.range (chainEnergy (N := n + 1) α β) ∧
    Set.range (finiteLadder (show 0 < m + 3 by omega)
      (fun k => ringEnergy α β (ZMod.finEquiv (m + 3) k))).energy =
      Set.range (ringEnergy (N := m + 3) α β) := by
  refine ⟨ladder_range _ _, ?_⟩
  rw [ladder_range]
  ext e
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(ZMod.finEquiv _).symm k, by simp⟩

theorem paired_modes_triangle (α β : ℝ) :
    (1 : ZMod 3) ≠ -1 ∧ ringEnergy α β (1 : ZMod 3) = ringEnergy α β (-1 : ZMod 3) := by
  exact ⟨by decide, (ring_reflection α β (1 : ZMod 3)).symm⟩

end HMOSPEC
