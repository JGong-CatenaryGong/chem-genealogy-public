/-
  Main statements and proofs for TH-000199: Finite Continuous-Time Markov
  Chains and Kolmogorov Equations.

  TH-000199 主陈述与证明：速率矩阵生成的矩阵指数解、前向/后向 Kolmogorov
  方程、随机矩阵性质、半群性质、行概率演化，以及不可约性下平稳分布的存在、
  唯一、严格正性与长时间收敛。
-/
import Definitions
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Order.Filter.AtTopBot.Floor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Algebra.Order.Field.GeomSum

open scoped Matrix Matrix.Norms.Operator BigOperators Topology
open Filter

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
attribute [-instance] instTopologicalSpaceMatrix

namespace CTMC

variable {S : Type*} [Fintype S] [DecidableEq S]

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma IsRateMatrix.row_sum_zero {Q : Mat S} (hQ : IsRateMatrix Q) (i : S) :
    ∑ j, Q i j = 0 := by
  have h := hQ.2 i
  have hs : ∑ j, Q i j = Q i i + ∑ j ∈ Finset.univ.erase i, Q i j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  rw [hs, h]
  ring

lemma IsRateMatrix.diag_nonpos {Q : Mat S} (hQ : IsRateMatrix Q) (i : S) :
    Q i i ≤ 0 := by
  rw [hQ.2 i, neg_nonpos]
  exact Finset.sum_nonneg fun j hj => hQ.1 i j (Finset.ne_of_mem_erase hj).symm

lemma expQ_zero (Q : Mat S) : expQ 0 Q = 1 := by
  simp [expQ]

lemma expQ_add (t s : ℝ) (Q : Mat S) :
    expQ (t + s) Q = expQ t Q * expQ s Q := by
  unfold expQ
  rw [add_smul]
  have hc : Commute (t • Q) (s • Q) := ((Commute.refl Q).smul_left t).smul_right s
  exact NormedSpace.exp_add_of_commute hc

lemma expQ_add_comm (t s : ℝ) (Q : Mat S) :
    expQ t Q * expQ s Q = expQ s Q * expQ t Q := by
  rw [← expQ_add, add_comm, expQ_add]

lemma expQ_hasDerivAt_forward (t : ℝ) (Q : Mat S) :
    HasDerivAt (fun u : ℝ => expQ u Q) (expQ t Q * Q) t := by
  change HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Q))
    (NormedSpace.exp (t • Q) * Q) t
  exact hasDerivAt_exp_smul_const Q t

lemma expQ_hasDerivAt_backward (t : ℝ) (Q : Mat S) :
    HasDerivAt (fun u : ℝ => expQ u Q) (Q * expQ t Q) t := by
  change HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Q))
    (Q * NormedSpace.exp (t • Q)) t
  exact hasDerivAt_exp_smul_const' Q t

/-- Coordinate extraction from a matrix `HasSum`. -/
lemma hasSum_matrix_entry {ι : Type*} {f : ι → Mat S} {g : Mat S}
    (h : HasSum f g) (i j : S) : HasSum (fun n => f n i j) (g i j) := by
  have h1 := (Pi.hasSum.mp h) i
  exact (Pi.hasSum.mp h1) j

lemma hasSum_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (h : ∀ i ∈ s, HasSum (f i) (g i)) :
    HasSum (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSum_zero
  | insert a s ha ih =>
      have ha' : HasSum (f a) (g a) := h a (Finset.mem_insert_self a s)
      have hs' : ∀ i ∈ s, HasSum (f i) (g i) := fun i hi =>
        h i (Finset.mem_insert_of_mem hi)
      have ih' := ih hs'
      simpa [Finset.sum_insert ha, Finset.sum_insert ha] using ha'.add ih'

lemma IsRateMatrix.mulVec_one_zero {Q : Mat S} (hQ : IsRateMatrix Q) :
    Q *ᵥ (1 : S → ℝ) = 0 := by
  funext i
  simp [Matrix.mulVec, dotProduct, hQ.row_sum_zero i]

lemma IsRateMatrix.pow_mulVec_one_zero {Q : Mat S} (hQ : IsRateMatrix Q) (n : ℕ) (hn : 0 < n) :
    (Q ^ n) *ᵥ (1 : S → ℝ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ]
  rw [← Matrix.mulVec_mulVec]
  rw [hQ.mulVec_one_zero]
  simp

-- Check smul_pow
#check smul_pow
#check Matrix.mulVec_mulVec

lemma expQ_mulVec_one {Q : Mat S} (hQ : IsRateMatrix Q) (t : ℝ) :
    expQ t Q *ᵥ (1 : S → ℝ) = 1 := by
  have hExp : HasSum (fun n => ((n.factorial : ℝ)⁻¹) • (t • Q) ^ n) (expQ t Q) := by
    unfold expQ
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Q)
  funext i
  have hrow : HasSum (fun n => ∑ j, (((n.factorial : ℝ)⁻¹) • (t • Q) ^ n) i j)
      (∑ j, expQ t Q i j) := by
    have hj : ∀ j ∈ (Finset.univ : Finset S),
        HasSum (fun n => (((n.factorial : ℝ)⁻¹) • (t • Q) ^ n) i j)
          (expQ t Q i j) := by
      intro j hj
      exact hasSum_matrix_entry hExp i j
    exact hasSum_finset_sum Finset.univ hj
  have hzero : ∀ n : ℕ, n ≠ 0 → ∑ j, (((n.factorial : ℝ)⁻¹) • (t • Q) ^ n) i j = 0 := by
    intro n hn
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hmat : ∑ j, (((n.factorial : ℝ)⁻¹) • (t • Q) ^ n) i j
        = (((n.factorial : ℝ)⁻¹) • ((t • Q) ^ n *ᵥ (1 : S → ℝ))) i := by
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [hmat]
    have hpow : (t • Q) ^ n *ᵥ (1 : S → ℝ) = 0 := by
      rw [smul_pow]
      rw [Matrix.smul_mulVec, hQ.pow_mulVec_one_zero n hpos]
      simp
    rw [hpow]
    simp
  have hsimple : HasSum (fun n => ∑ j, (((n.factorial : ℝ)⁻¹) • (t • Q) ^ n) i j)
      (1 : ℝ) := by
    have hcoef : (fun n : ℕ => ∑ j, (((n.factorial : ℝ)⁻¹) • (t • Q) ^ n) i j)
        = fun n => if n = 0 then (1 : ℝ) else 0 := by
      funext n
      by_cases hn : n = 0
      · subst hn
        simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      · rw [if_neg hn]
        exact hzero n hn
    rw [hcoef]
    have hsingle := hasSum_single (f := fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 0
      (by intro b hb; simp [hb])
    simpa using hsingle
  have heq : (∑ j, expQ t Q i j) = 1 := hrow.unique hsimple
  simpa [Matrix.mulVec, dotProduct] using heq

end CTMC

namespace CTMC

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma rateShift_pos_of_isRateMatrix {Q : Mat S} (hQ : IsRateMatrix Q) :
    0 < rateShift Q := by
  unfold rateShift
  have : 0 ≤ ∑ i, (-(Q i i)) := Finset.sum_nonneg fun i _ => by
    linarith [hQ.diag_nonpos i]
  linarith

lemma rateShift_add_diag_pos {Q : Mat S} (hQ : IsRateMatrix Q) (i : S) :
    0 < rateShift Q + Q i i := by
  unfold rateShift
  have hsum : ∑ k, (-(Q k k)) = (-(Q i i)) + ∑ k ∈ Finset.univ.erase i, (-(Q k k)) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  rw [hsum]
  have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase i, (-(Q k k)) :=
    Finset.sum_nonneg fun k _ => by linarith [hQ.diag_nonpos k]
  linarith

lemma uniformizedMatrix_apply_diag {Q : Mat S} (hlam : rateShift Q ≠ 0) (i : S) :
    uniformizedMatrix Q i i = (rateShift Q + Q i i) / rateShift Q := by
  unfold uniformizedMatrix
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, if_true, smul_eq_mul]
  rw [div_eq_mul_inv, add_mul, mul_inv_cancel₀ hlam]
  ring

lemma uniformizedMatrix_nonneg {Q : Mat S} (hQ : IsRateMatrix Q) :
    ∀ i j, 0 ≤ uniformizedMatrix Q i j := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [uniformizedMatrix_apply_diag (rateShift_pos_of_isRateMatrix hQ).ne']
    have hlam := rateShift_pos_of_isRateMatrix hQ
    have hdiag := rateShift_add_diag_pos hQ i
    positivity
  · have hoff := hQ.1 i j hij
    have hlam := rateShift_pos_of_isRateMatrix hQ
    have hval : uniformizedMatrix Q i j = (rateShift Q)⁻¹ * Q i j := by
      unfold uniformizedMatrix
      simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hij]
    rw [hval]
    positivity

lemma uniformizedMatrix_diag_pos {Q : Mat S} (hQ : IsRateMatrix Q) (i : S) :
    0 < uniformizedMatrix Q i i := by
  rw [uniformizedMatrix_apply_diag (rateShift_pos_of_isRateMatrix hQ).ne']
  have hlam := rateShift_pos_of_isRateMatrix hQ
  have hdiag := rateShift_add_diag_pos hQ i
  positivity

lemma uniformizedMatrix_offdiag_pos_of_pos {Q : Mat S} (hQ : IsRateMatrix Q)
    {i j : S} (hij : 0 < Q i j) : 0 < uniformizedMatrix Q i j := by
  have hne : i ≠ j := by
    intro h; subst h; linarith [hQ.diag_nonpos i]
  have hlam := rateShift_pos_of_isRateMatrix hQ
  have hval : uniformizedMatrix Q i j = (rateShift Q)⁻¹ * Q i j := by
    unfold uniformizedMatrix
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hne]
  rw [hval]
  positivity

lemma uniformizedMatrix_pow_nonneg {Q : Mat S} (hQ : IsRateMatrix Q) (n : ℕ) :
    ∀ i j, 0 ≤ (uniformizedMatrix Q ^ n) i j := by
  induction n with
  | zero =>
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply, hij]
  | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ =>
        mul_nonneg (ih i l) (uniformizedMatrix_nonneg hQ l j)

lemma uniformizedMatrix_pow_pos_of_path {Q : Mat S} (hQ : IsRateMatrix Q)
    {i j : S} (p : PosPath Q i j) :
    ∃ m : ℕ, 0 < (uniformizedMatrix Q ^ m) i j := by
  induction p with
  | edge hij =>
      refine ⟨1, ?_⟩
      simpa using uniformizedMatrix_offdiag_pos_of_pos hQ hij
  | trans p1 p2 ih1 ih2 =>
      rename_i i mid k
      obtain ⟨m1, hm1⟩ := ih1
      obtain ⟨m2, hm2⟩ := ih2
      refine ⟨m1 + m2, ?_⟩
      rw [pow_add, Matrix.mul_apply]
      have hterm : 0 < (uniformizedMatrix Q ^ m1) i mid * (uniformizedMatrix Q ^ m2) mid k :=
        mul_pos hm1 hm2
      exact Finset.sum_pos' (fun l _ => mul_nonneg
        (uniformizedMatrix_pow_nonneg hQ m1 i l)
        (uniformizedMatrix_pow_nonneg hQ m2 l k))
        ⟨mid, Finset.mem_univ mid, hterm⟩


lemma matrix_pow_nonneg {A : Mat S} (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) :
    ∀ i j, 0 ≤ (A ^ n) i j := by
  induction n with
  | zero =>
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply, hij]
  | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

lemma exp_smul_one (c : ℝ) :
    NormedSpace.exp (c • (1 : Mat S)) = Real.exp c • (1 : Mat S) := by
  have hdiag : c • (1 : Mat S) = Matrix.diagonal (fun _ : S => c) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    · simp [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, hij]
  rw [hdiag, Matrix.exp_diagonal]
  have hval : NormedSpace.exp (fun _ : S => c) = fun _ => Real.exp c := by
    funext i
    rw [Pi.exp_def]
    exact (congr_fun Real.exp_eq_exp_ℝ c).symm
  rw [hval]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  · simp [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, hij]

lemma exp_smul_matrix_nonneg {A : Mat S} (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : 0 ≤ c) :
    ∀ i j, 0 ≤ NormedSpace.exp (c • A) i j := by
  have hExp : HasSum (fun n => ((n.factorial : ℝ)⁻¹) • (c • A) ^ n)
      (NormedSpace.exp (c • A)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c • A)
  have hterm : ∀ n i j, 0 ≤ (((n.factorial : ℝ)⁻¹) • (c • A) ^ n) i j := by
    intro n i j
    rw [Matrix.smul_apply, smul_eq_mul, smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hc n) (matrix_pow_nonneg hA n i j))
  intro i j
  exact HasSum.nonneg (fun n => hterm n i j) (hasSum_matrix_entry hExp i j)

lemma exp_smul_matrix_pos {A : Mat S} (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : 0 < c)
    {i j : S} (hpos : ∃ m : ℕ, 0 < (A ^ m) i j) :
    0 < NormedSpace.exp (c • A) i j := by
  have hExp : HasSum (fun n => ((n.factorial : ℝ)⁻¹) • (c • A) ^ n)
      (NormedSpace.exp (c • A)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c • A)
  have hterm : ∀ n i j, 0 ≤ (((n.factorial : ℝ)⁻¹) • (c • A) ^ n) i j := by
    intro n i j
    rw [Matrix.smul_apply, smul_eq_mul, smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hc.le n) (matrix_pow_nonneg hA n i j))
  obtain ⟨m, hm⟩ := hpos
  have hpos_term : 0 < (((m.factorial : ℝ)⁻¹) • (c • A) ^ m) i j := by
    rw [Matrix.smul_apply, smul_eq_mul, smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (by positivity) (mul_pos (pow_pos hc m) hm)
  have hsum := hasSum_matrix_entry hExp i j
  have htsum := hsum.summable.tsum_pos (fun n => hterm n i j) m hpos_term
  rwa [hsum.tsum_eq] at htsum

lemma expQ_eq_smul_exp_uniformized {Q : Mat S} (hQ : IsRateMatrix Q) (t : ℝ) :
    expQ t Q = Real.exp (-(t * rateShift Q)) •
      NormedSpace.exp ((t * rateShift Q) • uniformizedMatrix Q) := by
  have hlam := rateShift_pos_of_isRateMatrix hQ
  have hlam_ne : rateShift Q ≠ 0 := hlam.ne'
  have hQeq : Q = (rateShift Q) • (uniformizedMatrix Q - 1) := by
    unfold uniformizedMatrix
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
  have hc : Commute ((t * rateShift Q) • uniformizedMatrix Q)
      ((-(t * rateShift Q)) • (1 : Mat S)) :=
    (Commute.one_right ((t * rateShift Q) • uniformizedMatrix Q)).smul_right
      (-(t * rateShift Q))
  have hsplit : (t * rateShift Q) • (uniformizedMatrix Q - 1) =
      (t * rateShift Q) • uniformizedMatrix Q +
        (-(t * rateShift Q)) • (1 : Mat S) := by
    rw [sub_eq_add_neg, smul_add, smul_neg, ← neg_smul]
  calc
    expQ t Q = NormedSpace.exp (t • Q) := rfl
    _ = NormedSpace.exp ((t * rateShift Q) • uniformizedMatrix Q +
          (-(t * rateShift Q)) • (1 : Mat S)) := by
        conv_lhs => rw [hQeq]
        rw [smul_smul, hsplit]
    _ = NormedSpace.exp ((t * rateShift Q) • uniformizedMatrix Q) *
          NormedSpace.exp ((-(t * rateShift Q)) • (1 : Mat S)) := by
        exact NormedSpace.exp_add_of_commute
          (x := (t * rateShift Q) • uniformizedMatrix Q)
          (y := (-(t * rateShift Q)) • (1 : Mat S)) hc
    _ = Real.exp (-(t * rateShift Q)) •
          NormedSpace.exp ((t * rateShift Q) • uniformizedMatrix Q) := by
        rw [exp_smul_one, Matrix.mul_smul, Matrix.mul_one]

lemma uniformizedMatrix_pow_pos {Q : Mat S} (hQ : IsRateMatrix Q) (hirr : Irreducible Q) :
    ∀ i j : S, ∃ m : ℕ, 0 < (uniformizedMatrix Q ^ m) i j := by
  intro i j
  by_cases hij : i = j
  · subst hij
    refine ⟨0, ?_⟩
    simp
  · exact uniformizedMatrix_pow_pos_of_path hQ (hirr i j hij)

lemma expQ_pos_of_irreducible {Q : Mat S} (hQ : IsRateMatrix Q) (hirr : Irreducible Q)
    {t : ℝ} (ht : 0 < t) : ∀ i j : S, 0 < expQ t Q i j := by
  have hlam := rateShift_pos_of_isRateMatrix hQ
  have hc : 0 < t * rateShift Q := mul_pos ht hlam
  have hA : ∀ i j, 0 ≤ uniformizedMatrix Q i j := uniformizedMatrix_nonneg hQ
  intro i j
  rw [expQ_eq_smul_exp_uniformized hQ t]
  have hpos := exp_smul_matrix_pos hA hc (uniformizedMatrix_pow_pos hQ hirr i j)
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (Real.exp_pos _) hpos


lemma expQ_commute (t : ℝ) (Q : Mat S) : Commute (expQ t Q) Q := by
  unfold expQ
  exact (((Commute.refl Q).smul_left t)).exp_left

lemma expQ_mul_Q (t : ℝ) (Q : Mat S) : expQ t Q * Q = Q * expQ t Q :=
  (expQ_commute t Q).eq

lemma expQ_stochastic {Q : Mat S} (hQ : IsRateMatrix Q) {t : ℝ} (ht : 0 ≤ t) :
    expQ t Q ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    have hlam := rateShift_pos_of_isRateMatrix hQ
    have hc : 0 ≤ t * rateShift Q := mul_nonneg ht hlam.le
    have hA : ∀ i j, 0 ≤ uniformizedMatrix Q i j := uniformizedMatrix_nonneg hQ
    rw [expQ_eq_smul_exp_uniformized hQ t]
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.exp_pos _).le (exp_smul_matrix_nonneg hA hc i j)
  · intro i
    have h := congr_fun (expQ_mulVec_one hQ t) i
    simpa [Matrix.mulVec, dotProduct] using h

lemma hasDerivAt_matrix_entry {f : ℝ → Mat S} {f' : Mat S} {t : ℝ}
    (h : HasDerivAt f f' t) (i j : S) :
    HasDerivAt (fun u : ℝ => f u i j) (f' i j) t := by
  let E : Mat S →L[ℝ] ℝ :=
    (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have h' := E.hasFDerivAt.comp_hasDerivAt t h
  convert h' using 1
  · funext u; rfl
  · rfl

lemma expQ_entry_hasDerivAt_forward (t : ℝ) (Q : Mat S) (i j : S) :
    HasDerivAt (fun u : ℝ => expQ u Q i j) ((expQ t Q * Q) i j) t :=
  hasDerivAt_matrix_entry (expQ_hasDerivAt_forward t Q) i j

lemma expQ_entry_hasDerivAt_neg (t : ℝ) (Q : Mat S) (i j : S) :
    HasDerivAt (fun u : ℝ => expQ (-u) Q i j) (-((expQ (-t) Q * Q) i j)) t := by
  have hcomp := HasDerivAt.scomp t (expQ_entry_hasDerivAt_forward (-t) Q i j)
    (hasDerivAt_neg t)
  convert hcomp using 1
  · funext u; rfl
  · simp

lemma rowEvolution_hasDerivAt (p0 : S → ℝ) (t : ℝ) (Q : Mat S) :
    HasDerivAt (fun u : ℝ => p0 ᵥ* expQ u Q) ((p0 ᵥ* expQ t Q) ᵥ* Q) t := by
  rw [hasDerivAt_pi]
  intro j
  have hsum : HasDerivAt (fun u : ℝ => ∑ i, p0 i * expQ u Q i j)
      (∑ i, p0 i * ((expQ t Q * Q) i j)) t := by
    refine HasDerivAt.fun_sum ?_
    intro i hi
    exact (expQ_entry_hasDerivAt_forward t Q i j).const_mul (p0 i)
  have hfun : (fun u : ℝ => (p0 ᵥ* expQ u Q) j) =
      (fun u : ℝ => ∑ i, p0 i * expQ u Q i j) := by
    funext u
    simp [Matrix.vecMul, dotProduct]
  have hderiv : ((p0 ᵥ* expQ t Q) ᵥ* Q) j =
      ∑ i, p0 i * ((expQ t Q * Q) i j) := by
    simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hfun, hderiv]
  exact hsum

lemma expQ_ode_solution_unique {Q : Mat S} {P : ℝ → Mat S}
    (hP : ∀ t : ℝ, HasDerivAt P (P t * Q) t) (h0 : P 0 = 1) (t : ℝ) :
    P t = expQ t Q := by
  have hcomm : Q * expQ (-t) Q = expQ (-t) Q * Q :=
    (expQ_commute (-t) Q).eq.symm
  have hFentry : ∀ (i j : S) (u : ℝ),
      HasDerivAt (fun v : ℝ => (P v * expQ (-v) Q) i j) 0 u := by
    intro i j u
    have hsum : HasDerivAt
        (fun v : ℝ => ∑ k, P v i k * expQ (-v) Q k j)
        (∑ k, (((P u * Q) i k) * expQ (-u) Q k j +
               P u i k * (-((expQ (-u) Q * Q) k j)))) u := by
      refine HasDerivAt.fun_sum ?_
      intro k hk
      have h1 : HasDerivAt (fun v : ℝ => P v i k) ((P u * Q) i k) u :=
        hasDerivAt_matrix_entry (hP u) i k
      have h2 : HasDerivAt (fun v : ℝ => expQ (-v) Q k j)
          (-((expQ (-u) Q * Q) k j)) u :=
        expQ_entry_hasDerivAt_neg u Q k j
      exact h1.mul h2
    have hfun : (fun v : ℝ => (P v * expQ (-v) Q) i j) =
        (fun v : ℝ => ∑ k, P v i k * expQ (-v) Q k j) := by
      funext v
      simp [Matrix.mul_apply]
    rw [hfun]
    convert hsum using 1
    -- simplify derivative to zero
    have hcomm_u : Q * expQ (-u) Q = expQ (-u) Q * Q :=
      (expQ_commute (-u) Q).eq.symm
    have hcomm_entry : ∀ l j : S,
        ∑ k, Q l k * expQ (-u) Q k j = ∑ k, expQ (-u) Q l k * Q k j := by
      intro l j
      have := congr_fun (congr_fun hcomm_u l) j
      simpa [Matrix.mul_apply] using this
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_neg,
      Finset.sum_add_distrib]
    rw [Finset.sum_neg_distrib]
    have hT1 : (∑ x, ∑ l, P u i l * Q l x * expQ (-u) Q x j)
        = ∑ x, ∑ l, P u i x * (expQ (-u) Q x l * Q l j) := by
      calc
        ∑ x, ∑ l, P u i l * Q l x * expQ (-u) Q x j
          = ∑ l, ∑ x, P u i l * Q l x * expQ (-u) Q x j := Finset.sum_comm
        _ = ∑ l, P u i l * (∑ x, Q l x * expQ (-u) Q x j) := by
              apply Finset.sum_congr rfl
              intro l hl
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x hx
              ring
        _ = ∑ l, P u i l * (∑ x, expQ (-u) Q l x * Q x j) := by
              apply Finset.sum_congr rfl
              intro l hl
              rw [hcomm_entry l j]
        _ = ∑ l, ∑ x, P u i l * (expQ (-u) Q l x * Q x j) := by
              apply Finset.sum_congr rfl
              intro l hl
              rw [Finset.mul_sum]
        _ = ∑ x, ∑ l, P u i x * (expQ (-u) Q x l * Q l j) := rfl
    rw [← hT1]
    ring
  have hconst_entry : ∀ i j, (P t * expQ (-t) Q) i j = (P 0 * expQ (0) Q) i j := by
    intro i j
    have hdiff : Differentiable ℝ (fun v : ℝ => (P v * expQ (-v) Q) i j) :=
      fun v => (hFentry i j v).differentiableAt
    have hzero : ∀ v : ℝ, deriv (fun v : ℝ => (P v * expQ (-v) Q) i j) v = 0 :=
      fun v => (hFentry i j v).deriv
    have h := is_const_of_deriv_eq_zero hdiff hzero t 0
    simpa using h
  have hmatrix : P t * expQ (-t) Q = 1 := by
    have hm : P t * expQ (-t) Q = P 0 * expQ (-0) Q :=
      Matrix.ext fun i j => hconst_entry i j
    have h00 : P 0 * expQ (-0) Q = 1 := by
      simpa [h0, expQ_zero]
    exact hm.trans h00
  have hnegpos : expQ (-t) Q * expQ t Q = 1 := by
    rw [← expQ_add, neg_add_cancel, expQ_zero]
  calc
    P t = P t * 1 := by rw [Matrix.mul_one]
    _ = P t * (expQ (-t) Q * expQ t Q) := by rw [hnegpos]
    _ = (P t * expQ (-t) Q) * expQ t Q := by rw [Matrix.mul_assoc]
    _ = 1 * expQ t Q := by rw [hmatrix]
    _ = expQ t Q := by rw [Matrix.one_mul]


section StationaryTheory

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma l1_nonneg (v : S → ℝ) : 0 ≤ l1 v :=
  Finset.sum_nonneg fun i _ => abs_nonneg (v i)

lemma l1_eq_zero_iff {v : S → ℝ} : l1 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hsum := Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun j => |v j|) (fun j _ => abs_nonneg (v j))
    have hzero : |v i| = 0 := by
      have hi := (hsum.mp h) i (Finset.mem_univ i)
      exact hi
    simpa using abs_eq_zero.mp hzero
  · intro h
    simp [l1, h]

lemma l1_smul {c : ℝ} (v : S → ℝ) : l1 (c • v) = |c| * l1 v := by
  simp [l1, Finset.mul_sum, abs_mul]

lemma l1_prob_le_two {μ ν : S → ℝ} (hμ : IsProb μ) (hν : IsProb ν) :
    l1 (μ - ν) ≤ 2 := by
  have h : ∀ i, |μ i - ν i| ≤ μ i + ν i := by
    intro i
    calc
      |μ i - ν i| ≤ |μ i| + |ν i| := abs_sub _ _
      _ = μ i + ν i := by rw [abs_of_nonneg (hμ.1 i), abs_of_nonneg (hν.1 i)]
  calc
    l1 (μ - ν) = ∑ i, |μ i - ν i| := by simp [l1, Pi.sub_apply]
    _ ≤ ∑ i, (μ i + ν i) := Finset.sum_le_sum fun i _ => h i
    _ = (∑ i, μ i) + ∑ i, ν i := Finset.sum_add_distrib
    _ = 2 := by rw [hμ.2, hν.2]; norm_num

lemma exists_pos_le_of_pos {M : Mat S} [Nonempty S] (hpos : ∀ i j, 0 < M i j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, ε ≤ M i j := by
  classical
  let f : S × S → ℝ := fun p => M p.1 p.2
  have hne : (Finset.univ : Finset (S × S)).Nonempty :=
    ⟨(Classical.arbitrary S, Classical.arbitrary S), Finset.mem_univ _⟩
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (S × S)) f hne
  refine ⟨f p, hpos p.1 p.2, ?_⟩
  intro i j
  exact hmin (i, j) (Finset.mem_univ (i, j))

lemma isProb_vecMul_of_rowStochastic {M : Mat S}
    (hM : M ∈ Matrix.rowStochastic ℝ S) {μ : S → ℝ} (hμ : IsProb μ) :
    IsProb (μ ᵥ* M) := by
  have hMsum := (Matrix.mem_rowStochastic_iff_sum.mp hM)
  constructor
  · intro j
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (hMsum.1 i j)
  · simp only [Matrix.vecMul, dotProduct]
    calc
      ∑ j, ∑ i, μ i * M i j = ∑ i, ∑ j, μ i * M i j := Finset.sum_comm
      _ = ∑ i, μ i * ∑ j, M i j := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
      _ = ∑ i, μ i := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hMsum.2 i, mul_one]
      _ = 1 := hμ.2

lemma rowStochastic_forall_nonneg {M : Mat S}
    (hM : M ∈ Matrix.rowStochastic ℝ S) : ∀ i j, 0 ≤ M i j :=
  (Matrix.mem_rowStochastic_iff_sum.mp hM).1

lemma rowStochastic_row_sum {M : Mat S}
    (hM : M ∈ Matrix.rowStochastic ℝ S) (i : S) : ∑ j, M i j = 1 :=
  (Matrix.mem_rowStochastic_iff_sum.mp hM).2 i

lemma l1_row_distance_le {M : Mat S} (hM : M ∈ Matrix.rowStochastic ℝ S)
    {ε : ℝ} (hε : ∀ i j, ε ≤ M i j) (i k : S) :
    l1 (fun j => M i j - M k j) ≤ 2 * (1 - (Fintype.card S : ℝ) * ε) := by
  have hbound : ∀ j, |M i j - M k j| ≤ (M i j - ε) + (M k j - ε) := by
    intro j
    rcases le_total (M i j) (M k j) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hε i j, hε k j]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hε i j, hε k j]
  calc
    l1 (fun j => M i j - M k j) = ∑ j, |M i j - M k j| := rfl
    _ ≤ ∑ j, ((M i j - ε) + (M k j - ε)) := Finset.sum_le_sum fun j _ => hbound j
    _ = (∑ j, M i j) + (∑ j, M k j) - 2 * ((Finset.card (Finset.univ : Finset S) : ℝ) * ε) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp [Finset.sum_const, Finset.card_univ]
        ring
    _ = 2 * (1 - (Fintype.card S : ℝ) * ε) := by
        rw [rowStochastic_row_sum hM i, rowStochastic_row_sum hM k]
        simp [Finset.card_univ]
        ring


lemma vecMul_sub_apply (α β : S → ℝ) (M : Mat S) (j : S) :
    (α ᵥ* M - β ᵥ* M) j = ∑ i, (α i - β i) * M i j := by
  simp only [Pi.sub_apply, Matrix.vecMul, dotProduct]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma convex_row_combo_identity {α β : S → ℝ} (hα : IsProb α) (hβ : IsProb β)
    (M : Mat S) (j : S) :
    (α ᵥ* M - β ᵥ* M) j = ∑ i, ∑ k, α i * β k * (M i j - M k j) := by
  simp only [Pi.sub_apply, Matrix.vecMul, dotProduct]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    calc
      α i * M i j = α i * M i j * ∑ k, β k := by rw [hβ.2, mul_one]
      _ = ∑ k, α i * M i j * β k := by rw [Finset.mul_sum]
      _ = ∑ k, α i * β k * M i j := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
  · calc
      ∑ k, β k * M k j = (∑ i, α i) * (∑ k, β k * M k j) := by rw [hα.2, one_mul]
      _ = ∑ i, α i * (∑ k, β k * M k j) := by rw [Finset.sum_mul]
      _ = ∑ i, ∑ k, α i * (β k * M k j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
      _ = ∑ i, ∑ k, α i * β k * M k j := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro k hk
          ring

lemma l1_vecMul_sub_le_of_row_bound {M : Mat S}
    {α β : S → ℝ} (hα : IsProb α) (hβ : IsProb β)
    {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ i k : S, l1 (fun j => M i j - M k j) ≤ 2 * c) :
    l1 (α ᵥ* M - β ᵥ* M) ≤ 2 * c := by
  have hstep1 : ∀ j : S, |(α ᵥ* M - β ᵥ* M) j| ≤
      ∑ i, ∑ k, α i * β k * |M i j - M k j| := by
    intro j
    rw [convex_row_combo_identity hα hβ M j]
    calc
      |∑ i, ∑ k, α i * β k * (M i j - M k j)|
        ≤ ∑ i, |∑ k, α i * β k * (M i j - M k j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ k, |α i * β k * (M i j - M k j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ k, α i * β k * |M i j - M k j| := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro k hk
          rw [abs_mul, abs_mul, abs_of_nonneg (hα.1 i), abs_of_nonneg (hβ.1 k)]
  calc
    l1 (α ᵥ* M - β ᵥ* M) = ∑ j, |(α ᵥ* M - β ᵥ* M) j| := rfl
    _ ≤ ∑ j, ∑ i, ∑ k, α i * β k * |M i j - M k j| :=
        Finset.sum_le_sum fun j _ => hstep1 j
    _ = ∑ i, ∑ k, ∑ j, α i * β k * |M i j - M k j| := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ k, α i * β k * (∑ j, |M i j - M k j|) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, α i * β k * (2 * c) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro k hk
        exact mul_le_mul_of_nonneg_left (hrow i k)
          (mul_nonneg (hα.1 i) (hβ.1 k))
    _ = 2 * c * (∑ i, α i) * (∑ k, β k) := by
        calc
          ∑ i, ∑ k, α i * β k * (2 * c)
            = (∑ i, ∑ k, α i * β k) * (2 * c) := by
                simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          _ = (∑ i, α i) * (∑ k, β k) * (2 * c) := by
                rw [← Finset.sum_mul_sum]
          _ = 2 * c * (∑ i, α i) * (∑ k, β k) := by ring
    _ = 2 * c := by
        rw [hα.2, hβ.2]
        ring


lemma max_zero_sub_max_neg_zero (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with hx | hx
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]

lemma abs_eq_max_zero_add_max_neg_zero (x : ℝ) :
    |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · simp [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
  · simp [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]

lemma rowStochastic_exists_contraction_factor {M : Mat S} [Nonempty S]
    (hM : M ∈ Matrix.rowStochastic ℝ S) (hpos : ∀ i j, 0 < M i j) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ μ ν : S → ℝ, IsProb μ → IsProb ν →
        l1 (μ ᵥ* M - ν ᵥ* M) ≤ c * l1 (μ - ν) := by
  classical
  obtain ⟨ε, hεpos, hε⟩ := exists_pos_le_of_pos hpos
  have hNpos : 0 < (Fintype.card S : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty S))
  have hsumε : ∑ j : S, ε = (Fintype.card S : ℝ) * ε := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hNε_le_one : (Fintype.card S : ℝ) * ε ≤ 1 := by
    rw [← hsumε]
    calc
      ∑ j : S, ε ≤ ∑ j : S, M (Classical.arbitrary S) j :=
        Finset.sum_le_sum fun j _ => hε (Classical.arbitrary S) j
      _ = 1 := rowStochastic_row_sum hM (Classical.arbitrary S)
  let c : ℝ := 1 - (Fintype.card S : ℝ) * ε
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c < 1 := by
    dsimp [c]
    have hNεpos : 0 < (Fintype.card S : ℝ) * ε := mul_pos hNpos hεpos
    linarith
  have hrow_bound : ∀ i k : S, l1 (fun j => M i j - M k j) ≤ 2 * c := by
    intro i k
    simpa [c] using l1_row_distance_le hM hε i k
  refine ⟨c, hc0, hc1, ?_⟩
  intro μ ν hμ hν
  let δ : S → ℝ := μ - ν
  have hδ_sum : ∑ i, δ i = 0 := by
    simp [δ, Pi.sub_apply, hμ.2, hν.2]
  let a : S → ℝ := fun i => max (δ i) 0
  let b : S → ℝ := fun i => max (-(δ i)) 0
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i => le_max_right _ _
  have hb_nonneg : ∀ i, 0 ≤ b i := fun i => le_max_right _ _
  have hδ_ab : ∀ i, δ i = a i - b i := by
    intro i
    dsimp [a, b]
    exact (max_zero_sub_max_neg_zero (δ i)).symm
  have habs : ∀ i, |δ i| = a i + b i := by
    intro i
    dsimp [a, b]
    exact abs_eq_max_zero_add_max_neg_zero (δ i)
  have hsum_ab : ∑ i, a i = ∑ i, b i := by
    have h : ∑ i, (a i - b i) = 0 := by
      have h' : ∑ i, (a i - b i) = ∑ i, δ i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hδ_ab i).symm
      rw [h', hδ_sum]
    rw [Finset.sum_sub_distrib] at h
    linarith
  have hl1δ_eq : l1 δ = 2 * ∑ i, a i := by
    have h : l1 δ = ∑ i, (a i + b i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact habs i
    rw [h, Finset.sum_add_distrib, hsum_ab]
    ring
  by_cases hTV : ∑ i, a i = 0
  · have hδzero : δ = 0 := by
      funext i
      have hai : a i = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ha_nonneg j)).mp hTV i
          (Finset.mem_univ i)
      have hbi : b i = 0 := by
        have hb_sum : ∑ j, b j = 0 := hsum_ab.symm.trans hTV
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb_nonneg j)).mp hb_sum i
          (Finset.mem_univ i)
      have hdi := hδ_ab i
      rw [hai, hbi] at hdi
      simpa using hdi
    have hlzero : l1 δ = 0 := by
      simp [l1, hδzero]
    have hμν : μ = ν := by
      funext i
      have hsub : μ i - ν i = 0 := by
        simpa [δ, Pi.sub_apply] using congr_fun hδzero i
      exact sub_eq_zero.mp hsub
    have hdiffzero : l1 (μ ᵥ* M - ν ᵥ* M) = 0 := by
      simp [hμν, l1]
    rw [hdiffzero, hlzero]
    simp
  · have hTVpos : 0 < ∑ i, a i :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => ha_nonneg i) (Ne.symm hTV)
    let TV : ℝ := ∑ i, a i
    let α : S → ℝ := fun i => TV⁻¹ * a i
    let β : S → ℝ := fun i => TV⁻¹ * b i
    have hTV_eq : TV = ∑ i, a i := rfl
    have hTV_pos : 0 < TV := hTVpos
    have hTV_ne : TV ≠ 0 := hTV_pos.ne'
    have hαprob : IsProb α := by
      constructor
      · intro i
        exact mul_nonneg (inv_nonneg.mpr hTV_pos.le) (ha_nonneg i)
      · dsimp [α]
        rw [← Finset.mul_sum]
        change TV⁻¹ * TV = 1
        exact inv_mul_cancel₀ hTV_ne
    have hβprob : IsProb β := by
      constructor
      · intro i
        exact mul_nonneg (inv_nonneg.mpr hTV_pos.le) (hb_nonneg i)
      · dsimp [β]
        rw [← Finset.mul_sum]
        have hbTV : ∑ i, b i = TV := by
          dsimp [TV]
          exact hsum_ab.symm
        rw [hbTV]
        exact inv_mul_cancel₀ hTV_ne
    have hcoef : ∀ i, TV * (α i - β i) = a i - b i := by
      intro i
      dsimp [α, β]
      rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ hTV_ne, one_mul]
    have hdiff_eq : μ ᵥ* M - ν ᵥ* M = TV • (α ᵥ* M - β ᵥ* M) := by
      funext j
      rw [Pi.smul_apply, smul_eq_mul, vecMul_sub_apply, vecMul_sub_apply]
      calc
        ∑ i, (μ i - ν i) * M i j
          = ∑ i, (a i - b i) * M i j := by
              apply Finset.sum_congr rfl
              intro i hi
              have hδi : μ i - ν i = δ i := rfl
              rw [hδi, hδ_ab i]
        _ = ∑ i, TV * (α i - β i) * M i j := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [← hcoef i]
        _ = TV * ∑ i, (α i - β i) * M i j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
    have htri := l1_vecMul_sub_le_of_row_bound hαprob hβprob hc0 hrow_bound
    calc
      l1 (μ ᵥ* M - ν ᵥ* M) = l1 (TV • (α ᵥ* M - β ᵥ* M)) := by rw [hdiff_eq]
      _ = |TV| * l1 (α ᵥ* M - β ᵥ* M) := l1_smul _
      _ = TV * l1 (α ᵥ* M - β ᵥ* M) := by rw [abs_of_pos hTV_pos]
      _ ≤ TV * (2 * c) := mul_le_mul_of_nonneg_left htri hTV_pos.le
      _ = c * l1 (μ - ν) := by
          rw [hl1δ_eq]
          dsimp [TV, δ]
          ring


lemma isProb_deltaVec (i : S) : IsProb (deltaVec i) := by
  classical
  constructor
  · intro j
    simp only [deltaVec]
    split_ifs <;> norm_num
  · simp [deltaVec]

lemma deltaVec_vecMul (i : S) (M : Mat S) :
    deltaVec i ᵥ* M = fun j => M i j := by
  classical
  funext j
  simp [deltaVec, Matrix.vecMul, dotProduct]

lemma isProb_vecMul_pow {M : Mat S} (hM : M ∈ Matrix.rowStochastic ℝ S)
    {μ : S → ℝ} (hμ : IsProb μ) (n : ℕ) :
    IsProb (μ ᵥ* (M ^ n)) := by
  induction n with
  | zero =>
      have h1 : μ ᵥ* (M ^ 0) = μ := by simp
      rw [h1]
      exact hμ
  | succ n ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact isProb_vecMul_of_rowStochastic hM ih

lemma contraction_iterate {M : Mat S} (hM : M ∈ Matrix.rowStochastic ℝ S) {c : ℝ}
    (hc0 : 0 ≤ c)
    (hcont : ∀ μ ν : S → ℝ, IsProb μ → IsProb ν →
      l1 (μ ᵥ* M - ν ᵥ* M) ≤ c * l1 (μ - ν))
    {μ ν : S → ℝ} (hμ : IsProb μ) (hν : IsProb ν) (n : ℕ) :
    l1 (μ ᵥ* (M ^ n) - ν ᵥ* (M ^ n)) ≤ c ^ n * l1 (μ - ν) := by
  induction n with
  | zero =>
      have h1 : μ ᵥ* (M ^ 0) = μ := by simp
      have h2 : ν ᵥ* (M ^ 0) = ν := by simp
      rw [h1, h2]
      simp
  | succ n ih =>
      have hμn : IsProb (μ ᵥ* (M ^ n)) := isProb_vecMul_pow hM hμ n
      have hνn : IsProb (ν ᵥ* (M ^ n)) := isProb_vecMul_pow hM hν n
      have hstep := hcont (μ ᵥ* (M ^ n)) (ν ᵥ* (M ^ n)) hμn hνn
      have hpowμ : μ ᵥ* (M ^ (n + 1)) = (μ ᵥ* (M ^ n)) ᵥ* M := by
        rw [pow_succ, ← Matrix.vecMul_vecMul]
      have hpowν : ν ᵥ* (M ^ (n + 1)) = (ν ᵥ* (M ^ n)) ᵥ* M := by
        rw [pow_succ, ← Matrix.vecMul_vecMul]
      rw [hpowμ, hpowν]
      calc
        l1 ((μ ᵥ* (M ^ n)) ᵥ* M - (ν ᵥ* (M ^ n)) ᵥ* M)
          ≤ c * l1 (μ ᵥ* (M ^ n) - ν ᵥ* (M ^ n)) := hstep
        _ ≤ c * (c ^ n * l1 (μ - ν)) := mul_le_mul_of_nonneg_left ih hc0
        _ = c ^ (n + 1) * l1 (μ - ν) := by rw [pow_succ]; ring


lemma l1_finset_sum_le {ι : Type*} (s : Finset ι) (v : ι → S → ℝ) :
    l1 (∑ k ∈ s, v k) ≤ ∑ k ∈ s, l1 (v k) := by
  simp only [l1, Finset.sum_apply]
  calc
    ∑ j : S, |∑ k ∈ s, v k j| ≤ ∑ j : S, ∑ k ∈ s, |v k j| :=
      Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ s, ∑ j : S, |v k j| := Finset.sum_comm

lemma l1_seq_sub_le (u : ℕ → S → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    l1 (u m - u n) ≤ ∑ k ∈ Finset.Ico n m, l1 (u (k + 1) - u k) := by
  let w : ℕ → S → ℝ := fun k => u (n + k)
  have htel : w (m - n) - w 0 = ∑ k ∈ Finset.range (m - n), (w (k + 1) - w k) :=
    (Finset.sum_range_sub w (m - n)).symm
  have hm : n + (m - n) = m := Nat.add_sub_of_le hnm
  have hwm : w (m - n) = u m := by simp [w, hm]
  have hw0 : w 0 = u n := by simp [w]
  have hl1tel : l1 (u m - u n) =
      l1 (∑ k ∈ Finset.range (m - n), (w (k + 1) - w k)) := by
    rw [← hwm, ← hw0, ← htel]
  calc
    l1 (u m - u n) = l1 (∑ k ∈ Finset.range (m - n), (w (k + 1) - w k)) := hl1tel
    _ ≤ ∑ k ∈ Finset.range (m - n), l1 (w (k + 1) - w k) :=
        l1_finset_sum_le _ _
    _ = ∑ k ∈ Finset.Ico n m, l1 (u (k + 1) - u k) := by
        rw [Finset.sum_Ico_eq_sum_range]
        apply Finset.sum_congr rfl
        intro k hk
        have : w (k + 1) = u (n + (k + 1)) := rfl
        have : w k = u (n + k) := rfl
        simp [w, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma rowStochastic_positive_exists_unique_tendsto {M : Mat S} [Nonempty S]
    (hM : M ∈ Matrix.rowStochastic ℝ S) (hpos : ∀ i j, 0 < M i j) :
    ∃ π : S → ℝ,
      IsProb π ∧ (∀ i, 0 < π i) ∧ π ᵥ* M = π ∧
      (∀ σ : S → ℝ, IsProb σ → σ ᵥ* M = σ → σ = π) ∧
      (∀ i j : S, Tendsto (fun n : ℕ => (M ^ n) i j) atTop (𝓝 (π j))) := by
  classical
  obtain ⟨c, hc0, hc1, hcont⟩ := rowStochastic_exists_contraction_factor hM hpos
  let i0 : S := Classical.arbitrary S
  let u : ℕ → S → ℝ := fun n j => (M ^ n) i0 j
  have hu_prob : ∀ n : ℕ, IsProb (u n) := by
    intro n
    have hrow : deltaVec i0 ᵥ* (M ^ n) = u n := by
      funext j
      rw [deltaVec_vecMul]
    rw [← hrow]
    exact isProb_vecMul_pow hM (isProb_deltaVec i0) n
  have hu_succ : ∀ n : ℕ, u (n + 1) = u n ᵥ* M := by
    intro n
    funext j
    simp [u, pow_succ, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hstep : ∀ n : ℕ, l1 (u (n + 2) - u (n + 1)) ≤ c * l1 (u (n + 1) - u n) := by
    intro n
    rw [hu_succ (n + 1), hu_succ n]
    exact hcont (u (n + 1)) (u n) (hu_prob (n + 1)) (hu_prob n)
  have hdiff : ∀ n : ℕ, l1 (u (n + 1) - u n) ≤ c ^ n * l1 (u 1 - u 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        change l1 (u (n + 2) - u (n + 1)) ≤ c ^ (n + 1) * l1 (u 1 - u 0)
        calc
          l1 (u (n + 2) - u (n + 1)) ≤ c * l1 (u (n + 1) - u n) := hstep n
          _ ≤ c * (c ^ n * l1 (u 1 - u 0)) := mul_le_mul_of_nonneg_left ih hc0
          _ = c ^ (n + 1) * l1 (u 1 - u 0) := by rw [pow_succ]; ring
  let C : ℝ := l1 (u 1 - u 0)
  have hC_nonneg : 0 ≤ C := l1_nonneg _
  let b : ℕ → ℝ := fun n => C * (c ^ n / (1 - c))
  have h1c_pos : 0 < 1 - c := by linarith
  have hb_tendsto : Tendsto b atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
    have hmul : Tendsto (fun n : ℕ => (C / (1 - c)) * c ^ n) atTop (𝓝 0) := by
      have h := hpow.const_mul (C / (1 - c))
      simpa using h
    refine hmul.congr' ?_
    filter_upwards with n
    dsimp [b]
    ring
  have hgeom : ∀ n m : ℕ,
      ∑ k ∈ Finset.Ico n m, c ^ k ≤ c ^ n / (1 - c) := by
    intro n m
    simpa using geom_sum_Ico_le_of_lt_one (x := c) hc0 hc1 (m := n) (n := m)
  have hbound : ∀ n m : ℕ, n ≤ m → l1 (u m - u n) ≤ b n := by
    intro n m hnm
    have htel := l1_seq_sub_le u hnm
    have hsum_bound :
        ∑ k ∈ Finset.Ico n m, l1 (u (k + 1) - u k) ≤ ∑ k ∈ Finset.Ico n m, c ^ k * C := by
      apply Finset.sum_le_sum
      intro k hk
      exact hdiff k
    calc
      l1 (u m - u n) ≤ ∑ k ∈ Finset.Ico n m, l1 (u (k + 1) - u k) := htel
      _ ≤ ∑ k ∈ Finset.Ico n m, c ^ k * C := hsum_bound
      _ = C * ∑ k ∈ Finset.Ico n m, c ^ k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring
      _ ≤ C * (c ^ n / (1 - c)) :=
          mul_le_mul_of_nonneg_left (hgeom n m) hC_nonneg
      _ = b n := rfl
  have hcauchy_coord : ∀ j : S, CauchySeq (fun n : ℕ => u n j) := by
    intro j
    refine cauchySeq_of_le_tendsto_0' b ?_ hb_tendsto
    intro n m hnm
    have hsingle : |u n j - u m j| ≤ l1 (u n - u m) := by
      have := Finset.single_le_sum (s := Finset.univ)
        (f := fun i : S => |(u n - u m) i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ j)
      simpa [l1, Pi.sub_apply] using this
    have hsym : l1 (u n - u m) = l1 (u m - u n) := by
      simp [l1, Pi.sub_apply, abs_sub_comm]
    have hreal : dist (u n j) (u m j) = |u n j - u m j| := Real.dist_eq _ _
    rw [hreal]
    calc
      |u n j - u m j| ≤ l1 (u n - u m) := hsingle
      _ = l1 (u m - u n) := hsym
      _ ≤ b n := hbound n m hnm
  have hconv_exists : ∀ j : S, ∃ L : ℝ, Tendsto (fun n : ℕ => u n j) atTop (𝓝 L) :=
    fun j => cauchySeq_tendsto_of_complete (hcauchy_coord j)
  let π : S → ℝ := fun j => Classical.choose (hconv_exists j)
  have hπ_lim_u : ∀ j : S, Tendsto (fun n : ℕ => u n j) atTop (𝓝 (π j)) :=
    fun j => Classical.choose_spec (hconv_exists j)
  have hπ_lim : ∀ j : S,
      Tendsto (fun n : ℕ => (M ^ n) i0 j) atTop (𝓝 (π j)) := by
    intro j
    simpa [u] using hπ_lim_u j
  have hπ_prob : IsProb π := by
    constructor
    · intro j
      exact ge_of_tendsto' (hπ_lim j) (fun n => (hu_prob n).1 j)
    · have hsum_tend : Tendsto (fun n : ℕ => ∑ j, (M ^ n) i0 j) atTop (𝓝 (∑ j, π j)) := by
        exact tendsto_finsetSum (s := Finset.univ)
          (f := fun j n => (M ^ n) i0 j) (x := atTop) (a := π)
          (fun j hj => hπ_lim j)
      have hconst : (fun n : ℕ => ∑ j, (M ^ n) i0 j) = fun _ => 1 := by
        funext n
        simpa [u] using (hu_prob n).2
      have h1tend : Tendsto (fun n : ℕ => ∑ j, (M ^ n) i0 j) atTop (𝓝 1) := by
        rw [hconst]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hsum_tend h1tend
  have hπ_stationary : π ᵥ* M = π := by
    funext j
    have hlhs : Tendsto (fun n : ℕ => ∑ i, (M ^ n) i0 i * M i j) atTop
        (𝓝 (∑ i, π i * M i j)) := by
      refine tendsto_finsetSum (s := Finset.univ)
        (f := fun i n => (M ^ n) i0 i * M i j)
        (a := fun i => π i * M i j) ?_
      intro i hi
      exact (hπ_lim i).mul_const (M i j)
    have hseq_eq : ∀ n : ℕ, ∑ i, (M ^ n) i0 i * M i j = (M ^ (n + 1)) i0 j := by
      intro n
      rw [pow_succ, Matrix.mul_apply]
    have hlhs' : Tendsto (fun n : ℕ => (M ^ (n + 1)) i0 j) atTop
        (𝓝 (∑ i, π i * M i j)) := by
      simpa [hseq_eq] using hlhs
    have hshift : Tendsto (fun n : ℕ => (M ^ (n + 1)) i0 j) atTop (𝓝 (π j)) := by
      have h := (hπ_lim j).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using h
    have heq : (∑ i, π i * M i j) = π j := tendsto_nhds_unique hlhs' hshift
    simpa [Matrix.vecMul, dotProduct] using heq
  have hπ_pos : ∀ i : S, 0 < π i := by
    intro j
    have hpos_exists : ∃ i : S, 0 < π i := by
      by_contra h
      push_neg at h
      have hsum_nonpos : ∑ i, π i ≤ 0 := Finset.sum_nonpos fun i _ => h i
      linarith [hπ_prob.2]
    obtain ⟨i1, hi1⟩ := hpos_exists
    have hfixj : π j = ∑ i, π i * M i j := by
      have := congr_fun hπ_stationary j
      simpa [Matrix.vecMul, dotProduct] using this.symm
    rw [hfixj]
    have hterm : 0 < π i1 * M i1 j := mul_pos hi1 (hpos i1 j)
    exact Finset.sum_pos'
      (fun i _ => mul_nonneg (hπ_prob.1 i) (hpos i j).le)
      ⟨i1, Finset.mem_univ i1, hterm⟩
  have hπ_pow : ∀ n : ℕ, π ᵥ* (M ^ n) = π := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ_stationary]
  have hpow_conv : ∀ i j : S,
      Tendsto (fun n : ℕ => (M ^ n) i j) atTop (𝓝 (π j)) := by
    intro i j
    have hbound_i : ∀ n : ℕ,
        l1 (fun k => (M ^ n) i k - π k) ≤ 2 * c ^ n := by
      intro n
      have hrow : (fun k => (M ^ n) i k) = deltaVec i ᵥ* (M ^ n) := by
        funext k
        rw [deltaVec_vecMul]
      have hiter := contraction_iterate hM hc0 hcont (isProb_deltaVec i) hπ_prob n
      rw [hπ_pow n] at hiter
      have hC := l1_prob_le_two (isProb_deltaVec i) hπ_prob
      calc
        l1 (fun k => (M ^ n) i k - π k)
          = l1 (deltaVec i ᵥ* (M ^ n) - π) := by
              have hfun : (fun k : S => (M ^ n) i k - π k) =
                  (deltaVec i ᵥ* (M ^ n)) - π := by
                funext k
                have hk : (M ^ n) i k = (deltaVec i ᵥ* (M ^ n)) k :=
                  congr_fun hrow k
                simp [Pi.sub_apply, hk]
              rw [hfun]
        _ ≤ c ^ n * l1 (deltaVec i - π) := hiter
        _ ≤ c ^ n * 2 := mul_le_mul_of_nonneg_left hC (pow_nonneg hc0 n)
        _ = 2 * c ^ n := by ring
    have hcoord_bound : ∀ n : ℕ, |(M ^ n) i j - π j| ≤ 2 * c ^ n := by
      intro n
      have hsingle : |((fun k => (M ^ n) i k - π k) j)| ≤
          l1 (fun k => (M ^ n) i k - π k) := by
        have := Finset.single_le_sum (s := Finset.univ)
          (f := fun k : S => |(M ^ n) i k - π k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ j)
        simpa [l1] using this
      exact le_trans hsingle (hbound_i n)
    have hlim2 : Tendsto (fun n : ℕ => 2 * c ^ n) atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
      have h := hpow.const_mul 2
      simpa using h
    have habs_zero : Tendsto (fun n : ℕ => |(M ^ n) i j - π j|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim2 ?_ ?_
      · intro n
        exact abs_nonneg _
      · intro n
        exact hcoord_bound n
    have hsub_zero : Tendsto (fun n : ℕ => (M ^ n) i j - π j) atTop (𝓝 0) := by
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs_zero
    exact tendsto_sub_nhds_zero_iff.mp hsub_zero
  refine ⟨π, hπ_prob, hπ_pos, hπ_stationary, ?_, hpow_conv⟩
  intro σ hσ hσM
  have hcontσ := hcont σ π hσ hπ_prob
  rw [hσM, hπ_stationary] at hcontσ
  have hLnonneg : 0 ≤ l1 (σ - π) := l1_nonneg _
  have hLzero : l1 (σ - π) = 0 := by
    by_contra hne
    have hLpos : 0 < l1 (σ - π) := lt_of_le_of_ne hLnonneg (Ne.symm hne)
    have hlt : c * l1 (σ - π) < l1 (σ - π) := by
      have : c * l1 (σ - π) < 1 * l1 (σ - π) :=
        mul_lt_mul_of_pos_right hc1 hLpos
      simpa using this
    linarith
  have hsubzero : σ - π = 0 := l1_eq_zero_iff.mp hLzero
  funext i
  have hi := congr_fun hsubzero i
  exact sub_eq_zero.mp (by simpa [Pi.sub_apply] using hi)


lemma expQ_nat (Q : Mat S) (n : ℕ) :
    expQ (n : ℝ) Q = (expQ 1 Q) ^ n := by
  induction n with
  | zero => simp [expQ_zero]
  | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
      rw [hcast, expQ_add, ih, pow_succ]

lemma rowFun_mul (A B : Mat S) (i : S) :
    rowFun (A * B) i = rowFun A i ᵥ* B := by
  funext j
  simp [rowFun, Matrix.mul_apply, Matrix.vecMul, dotProduct]

lemma rowFun_stochastic_iff {A : Mat S} (hA : A ∈ Matrix.rowStochastic ℝ S) (i : S) :
    IsProb (rowFun A i) := by
  constructor
  · intro j
    exact (Matrix.mem_rowStochastic_iff_sum.mp hA).1 i j
  · exact (Matrix.mem_rowStochastic_iff_sum.mp hA).2 i

lemma rowEvolution_entry_hasDerivAt (p0 : S → ℝ) (t : ℝ) (Q : Mat S) (j : S) :
    HasDerivAt (fun u : ℝ => (p0 ᵥ* expQ u Q) j) (((p0 ᵥ* expQ t Q) ᵥ* Q) j) t := by
  have h := rowEvolution_hasDerivAt p0 t Q
  exact (hasDerivAt_pi.mp h) j


lemma fixed_expQ_one_of_stationary {Q : Mat S} {σ : S → ℝ}
    (hσ : Stationary Q σ) :
    σ ᵥ* expQ 1 Q = σ := by
  funext j
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => (σ ᵥ* expQ u Q) j) 0 t := by
    intro t
    have h := rowEvolution_entry_hasDerivAt σ t Q j
    have hvec : (σ ᵥ* expQ t Q) ᵥ* Q = 0 := by
      calc
        (σ ᵥ* expQ t Q) ᵥ* Q = σ ᵥ* (expQ t Q * Q) := by rw [Matrix.vecMul_vecMul]
        _ = σ ᵥ* (Q * expQ t Q) := by rw [expQ_mul_Q]
        _ = (σ ᵥ* Q) ᵥ* expQ t Q := by rw [← Matrix.vecMul_vecMul]
        _ = 0 := by rw [hσ.2]; simp
    have hz : ((σ ᵥ* expQ t Q) ᵥ* Q) j = 0 := congr_fun hvec j
    rwa [hz] at h
  have hdiff : Differentiable ℝ (fun u : ℝ => (σ ᵥ* expQ u Q) j) :=
    fun t => (hderiv t).differentiableAt
  have hzero : ∀ t : ℝ, deriv (fun u : ℝ => (σ ᵥ* expQ u Q) j) t = 0 :=
    fun t => (hderiv t).deriv
  have h1 : (σ ᵥ* expQ 1 Q) j = (σ ᵥ* expQ 0 Q) j :=
    is_const_of_deriv_eq_zero hdiff hzero 1 0
  rw [expQ_zero] at h1
  simpa using h1

lemma stationary_of_fixed_expQ_one {Q : Mat S} (hQ : IsRateMatrix Q) {π : S → ℝ}
    (huniq : ∀ σ : S → ℝ, IsProb σ → σ ᵥ* expQ 1 Q = σ → σ = π)
    (hprob : IsProb π) (hfix : π ᵥ* expQ 1 Q = π) : Stationary Q π := by
  have hfix_t : ∀ t : ℝ, 0 < t → π ᵥ* expQ t Q = π := by
    intro t ht
    have hAprob : IsProb (π ᵥ* expQ t Q) :=
      isProb_vecMul_of_rowStochastic (expQ_stochastic hQ ht.le) hprob
    have hAfix : (π ᵥ* expQ t Q) ᵥ* expQ 1 Q = π ᵥ* expQ t Q := by
      calc
        (π ᵥ* expQ t Q) ᵥ* expQ 1 Q
          = π ᵥ* (expQ t Q * expQ 1 Q) := by rw [Matrix.vecMul_vecMul]
        _ = π ᵥ* (expQ 1 Q * expQ t Q) := by rw [expQ_add_comm]
        _ = (π ᵥ* expQ 1 Q) ᵥ* expQ t Q := by rw [← Matrix.vecMul_vecMul]
        _ = π ᵥ* expQ t Q := by rw [hfix]
    exact huniq (π ᵥ* expQ t Q) hAprob hAfix
  have hderiv_zero : HasDerivAt (fun u : ℝ => π ᵥ* expQ u Q) 0 1 := by
    have hconst : HasDerivAt (fun _ : ℝ => π) 0 (1 : ℝ) := hasDerivAt_const (1 : ℝ) π
    have heq : (fun u : ℝ => π ᵥ* expQ u Q) =ᶠ[𝓝 (1 : ℝ)] fun _ => π := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
      exact hfix_t u hu
    exact hconst.congr_of_eventuallyEq heq
  have hrow := rowEvolution_hasDerivAt π 1 Q
  have hval : ((π ᵥ* expQ 1 Q) ᵥ* Q) = 0 := hrow.unique hderiv_zero
  refine ⟨hprob, ?_⟩
  simpa [hfix] using hval


lemma rowFun_expQ_floor (Q : Mat S) (t : ℝ) (ht : 0 ≤ t) (i : S) :
    rowFun (expQ t Q) i =
      rowFun (expQ (t - (Nat.floor t : ℝ)) Q) i ᵥ* ((expQ 1 Q) ^ Nat.floor t) := by
  have hnle : ((Nat.floor t : ℕ) : ℝ) ≤ t := Nat.floor_le ht
  have hsum : t = (t - (Nat.floor t : ℝ)) + (Nat.floor t : ℝ) := by ring
  conv_lhs => rw [hsum]
  rw [expQ_add, expQ_nat, rowFun_mul]

theorem irreducible_generator_theory {Q : Mat S} [Nonempty S]
    (hQ : IsRateMatrix Q) (hirr : Irreducible Q) :
    ∃ π : S → ℝ,
      Stationary Q π ∧ (∀ i, 0 < π i) ∧
      (∀ σ : S → ℝ, Stationary Q σ → σ = π) ∧
      (∀ i j : S, Tendsto (fun t : ℝ => expQ t Q i j) atTop (𝓝 (π j))) := by
  classical
  let M : Mat S := expQ 1 Q
  have hM : M ∈ Matrix.rowStochastic ℝ S := by
    dsimp [M]
    exact expQ_stochastic hQ (by norm_num)
  have hMpos : ∀ i j : S, 0 < M i j := by
    dsimp [M]
    exact expQ_pos_of_irreducible hQ hirr (by norm_num)
  obtain ⟨π, hπ_prob, hπ_pos, hπM, huniqM, _hpow_conv⟩ :=
    rowStochastic_positive_exists_unique_tendsto hM hMpos
  have hπ_fixed_one : π ᵥ* expQ 1 Q = π := by simpa [M] using hπM
  have hπ_stat : Stationary Q π := by
    refine stationary_of_fixed_expQ_one hQ ?_ hπ_prob hπ_fixed_one
    intro σ hσ hσfix
    exact huniqM σ hσ (by simpa [M] using hσfix)
  have huniqQ : ∀ σ : S → ℝ, Stationary Q σ → σ = π := by
    intro σ hσ
    have hσM : σ ᵥ* M = σ := by
      have := fixed_expQ_one_of_stationary hσ
      simpa [M] using this
    exact huniqM σ hσ.1 hσM
  obtain ⟨c, hc0, hc1, hcont⟩ := rowStochastic_exists_contraction_factor hM hMpos
  have hπ_pow : ∀ n : ℕ, π ᵥ* (M ^ n) = π := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπM]
  have hconv : ∀ i j : S,
      Tendsto (fun t : ℝ => expQ t Q i j) atTop (𝓝 (π j)) := by
    intro i j
    have hμ_prob : ∀ t : ℝ, 0 ≤ t → IsProb (rowFun (expQ t Q) i) := by
      intro t ht
      exact rowFun_stochastic_iff (expQ_stochastic hQ ht) i
    have hbound_t : ∀ t : ℝ, 0 ≤ t →
        l1 (rowFun (expQ t Q) i - π) ≤ 2 * c ^ Nat.floor t := by
      intro t ht
      let s : ℝ := t - (Nat.floor t : ℝ)
      have hs_nonneg : 0 ≤ s := by
        dsimp [s]
        linarith [Nat.floor_le ht]
      have hμ_prob_s : IsProb (rowFun (expQ s Q) i) := hμ_prob s hs_nonneg
      have hiter := contraction_iterate hM hc0 hcont hμ_prob_s hπ_prob (Nat.floor t)
      have hC := l1_prob_le_two hμ_prob_s hπ_prob
      have hdecomp : rowFun (expQ t Q) i =
          rowFun (expQ s Q) i ᵥ* (M ^ Nat.floor t) := by
        have h := rowFun_expQ_floor Q t ht i
        simpa [s, M] using h
      calc
        l1 (rowFun (expQ t Q) i - π)
          = l1 (rowFun (expQ s Q) i ᵥ* (M ^ Nat.floor t) - π) := by rw [hdecomp]
        _ = l1 (rowFun (expQ s Q) i ᵥ* (M ^ Nat.floor t) -
              π ᵥ* (M ^ Nat.floor t)) := by rw [hπ_pow]
        _ ≤ c ^ Nat.floor t * l1 (rowFun (expQ s Q) i - π) := hiter
        _ ≤ c ^ Nat.floor t * 2 := mul_le_mul_of_nonneg_left hC (pow_nonneg hc0 _)
        _ = 2 * c ^ Nat.floor t := by ring
    have hcoord_t : ∀ t : ℝ, 0 ≤ t →
        |expQ t Q i j - π j| ≤ 2 * c ^ Nat.floor t := by
      intro t ht
      have hsingle : |expQ t Q i j - π j| ≤ l1 (rowFun (expQ t Q) i - π) := by
        have := Finset.single_le_sum (s := Finset.univ)
          (f := fun k : S => |(rowFun (expQ t Q) i - π) k|)
          (fun k _ => abs_nonneg _) (Finset.mem_univ j)
        simpa [l1, rowFun, Pi.sub_apply] using this
      exact le_trans hsingle (hbound_t t ht)
    have hfloor_tend : Tendsto (fun t : ℝ => Nat.floor t) atTop atTop :=
      tendsto_nat_floor_atTop
    have hpow_tend : Tendsto (fun n : ℕ => c ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1
    have hlim2 : Tendsto (fun t : ℝ => 2 * c ^ Nat.floor t) atTop (𝓝 0) := by
      have hcomp := hpow_tend.comp hfloor_tend
      have h := hcomp.const_mul 2
      simpa using h
    have habs : Tendsto (fun t : ℝ => |expQ t Q i j - π j|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2 ?_ ?_
      · filter_upwards with t
        exact abs_nonneg _
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        exact hcoord_t t ht
    have hsub : Tendsto (fun t : ℝ => expQ t Q i j - π j) atTop (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero _).2 habs
    exact tendsto_sub_nhds_zero_iff.mp hsub
  exact ⟨π, hπ_stat, hπ_pos, huniqQ, hconv⟩


lemma rowEvolution_zero (p0 : S → ℝ) (Q : Mat S) :
    rowEvolution p0 Q 0 = p0 := by
  funext i
  simp [rowEvolution, expQ_zero]

lemma rowEvolution_hasDerivAt' (p0 : S → ℝ) (t : ℝ) (Q : Mat S) :
    HasDerivAt (fun u : ℝ => rowEvolution p0 Q u)
      (rowEvolution p0 Q t ᵥ* Q) t := by
  simpa [rowEvolution] using rowEvolution_hasDerivAt p0 t Q

lemma rowEvolution_isProb {Q : Mat S} (hQ : IsRateMatrix Q) {p0 : S → ℝ}
    (hp0 : IsProb p0) {t : ℝ} (ht : 0 ≤ t) :
    IsProb (rowEvolution p0 Q t) :=
  isProb_vecMul_of_rowStochastic (expQ_stochastic hQ ht) hp0

theorem expQ_joint_solution (Q : Mat S) :
    expQ 0 Q = 1 ∧
      (∀ t : ℝ, HasDerivAt (fun u : ℝ => expQ u Q) (expQ t Q * Q) t) ∧
      (∀ t : ℝ, HasDerivAt (fun u : ℝ => expQ u Q) (Q * expQ t Q) t) :=
  ⟨expQ_zero Q, fun t => expQ_hasDerivAt_forward t Q,
    fun t => expQ_hasDerivAt_backward t Q⟩

theorem irreducible_stationary_convergence {Q : Mat S} [Nonempty S]
    (hQ : IsRateMatrix Q) (hirr : Irreducible Q) :
    ∃ π : S → ℝ,
      Stationary Q π ∧ (∀ i, 0 < π i) ∧
      (∀ σ : S → ℝ, Stationary Q σ → σ = π) ∧
      (∀ i j : S, Tendsto (fun t : ℝ => expQ t Q i j) atTop (𝓝 (π j))) :=
  irreducible_generator_theory hQ hirr

theorem irreducible_stationary_exists {Q : Mat S} [Nonempty S]
    (hQ : IsRateMatrix Q) (hirr : Irreducible Q) :
    ∃ π : S → ℝ, Stationary Q π ∧ (∀ i, 0 < π i) := by
  obtain ⟨π, hπ, hpos, _, _⟩ := irreducible_generator_theory hQ hirr
  exact ⟨π, hπ, hpos⟩

theorem irreducible_stationary_unique {Q : Mat S} [Nonempty S]
    (hQ : IsRateMatrix Q) (hirr : Irreducible Q)
    {π σ : S → ℝ} (hπ : Stationary Q π) (hσ : Stationary Q σ) : π = σ := by
  obtain ⟨π0, _, _, huniq, _⟩ := irreducible_generator_theory hQ hirr
  rw [huniq π hπ, huniq σ hσ]

theorem irreducible_stationary_pos {Q : Mat S} [Nonempty S]
    (hQ : IsRateMatrix Q) (hirr : Irreducible Q)
    {π : S → ℝ} (hπ : Stationary Q π) : ∀ i, 0 < π i := by
  obtain ⟨π0, _, hpos, huniq, _⟩ := irreducible_generator_theory hQ hirr
  have heq : π = π0 := huniq π hπ
  rw [heq]
  exact hpos

theorem irreducible_expQ_tendsto {Q : Mat S} [Nonempty S]
    (hQ : IsRateMatrix Q) (hirr : Irreducible Q)
    {π : S → ℝ} (hπ : Stationary Q π) :
    ∀ i j : S, Tendsto (fun t : ℝ => expQ t Q i j) atTop (𝓝 (π j)) := by
  obtain ⟨π0, _, _, huniq, hconv⟩ := irreducible_generator_theory hQ hirr
  have heq : π = π0 := huniq π hπ
  rw [heq]
  exact hconv

end StationaryTheory
end CTMC
