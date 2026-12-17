import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import ChemLean.Kernel.StatMech
import Mathlib.Tactic

/-!
Interface copy of left theory TH-000175 (version 1, submission sub_4495a56c3a8ae479cb81a015).
Declarations and signatures are unchanged.
-/

/-!
# Russell–Saunders term structure: definitions

The model works with **doubled** angular momenta `tL = 2L` and `tS = 2S`, so that both
integer and half-integer `L, S` are covered by natural numbers.

* `multiplicity tS = 2S + 1`
* a term `^(2S+1)L` has `termDimension tL tS = (2L+1)(2S+1)` magnetic states
* the allowed total angular momenta are `tJ = |tL - tS|, |tL - tS| + 2, …, tL + tS`,
  collected in `JValues tL tS`, each contributing `tJ + 1 = 2J + 1` states
* `coupledDimension` sums those contributions
* `mStates tJ` counts the `M_J` values of an integral `J` as a `Finset ℤ`
* `termLevels tL tS` embeds the term degeneracy into the kernel's discrete canonical
  ensemble (`ChemLean.Kernel.DiscreteEnsemble`) with unit degeneracy at zero energy.
-/

namespace LS

/-- Multiplicity `2S + 1` of a term, expressed through `tS = 2S`. -/
def multiplicity (tS : ℕ) : ℕ := tS + 1

/-- Number of magnetic states `(2L+1)(2S+1)` of an uncoupled Russell–Saunders term. -/
def termDimension (tL tS : ℕ) : ℕ := (tL + 1) * (tS + 1)

/-- `tJ` of the lowest allowed total angular momentum, i.e. `2|L - S| = |tL - tS|`. -/
def jHalf (tL tS : ℕ) : ℕ := Nat.max tL tS - Nat.min tL tS

/-- Allowed doubled total angular momenta `tJ = 2J`, with `J = |L-S|, …, L+S`. -/
def JValues (tL tS : ℕ) : Finset ℕ :=
  (Finset.range (Nat.min tL tS + 1)).image (fun k => jHalf tL tS + 2 * k)

/-- Total number of states obtained after recoupling, `∑_J (2J+1)`. -/
def coupledDimension (tL tS : ℕ) : ℕ := (JValues tL tS).sum (fun tJ => tJ + 1)

/-- The `M_J` values `-J, …, J` of an integral `J`, as a finite set of integers. -/
def mStates (tJ : ℕ) : Finset ℤ := Finset.Icc (-(tJ : ℤ)) (tJ : ℤ)

/-- Number of magnetic substates `2J + 1` of the level `J`. -/
def mStateCount (tJ : ℕ) : ℕ := (mStates tJ).card

/-- A degenerate ensemble over `n` microstates: all energies zero, unit degeneracy,
inverse temperature `β = 1`. Its kernel partition function is the number of states. -/
noncomputable def termEnsemble (n : ℕ) (h : 0 < n) :
    ChemLean.Kernel.DiscreteEnsemble (Fin n) :=
  { energy := fun _ => 0
    degeneracy := fun _ => 1
    degeneracy_pos := by intro i; norm_num
    beta := 1
    beta_pos := by norm_num
    nonempty := ⟨⟨0, h⟩⟩ }

/-- The Russell–Saunders term as a kernel discrete ensemble over its `(2L+1)(2S+1)`
magnetic states. -/
noncomputable def termLevels (tL tS : ℕ) :
    ChemLean.Kernel.DiscreteEnsemble (Fin (termDimension tL tS)) :=
  termEnsemble (termDimension tL tS) (Nat.mul_pos (Nat.succ_pos tL) (Nat.succ_pos tS))

end LS


open Finset

namespace LS

/-- Auxiliary telescoping block: `∑_{k=0}^{n} (d + 2k + 1) = (n+1)(d+n+1)`. -/
def blockSum (d n : ℕ) : ℕ := (Finset.range (n + 1)).sum (fun k => d + 2 * k + 1)

lemma blockSum_eq (d n : ℕ) : blockSum d n = (n + 1) * (d + n + 1) := by
  induction n with
  | zero => simp [blockSum]
  | succ m ih =>
      have hstep : blockSum d (m + 1) = blockSum d m + (d + 2 * (m + 1) + 1) := by
        simp [blockSum, Finset.sum_range_succ]
      rw [hstep, ih]
      ring_nf

lemma ls_min_mul_max (a b : ℕ) : Nat.min a b * Nat.max a b = a * b := by
  rcases Nat.le_total a b with h | h
  · simp [Nat.min_eq_left h, Nat.max_eq_right h]
  · simp [Nat.min_eq_right h, Nat.max_eq_left h, Nat.mul_comm]

lemma ls_min_add_max (a b : ℕ) : Nat.min a b + Nat.max a b = a + b := by
  rcases Nat.le_total a b with h | h
  · simp [Nat.min_eq_left h, Nat.max_eq_right h]
  · simp [Nat.min_eq_right h, Nat.max_eq_left h, Nat.add_comm]

lemma image_inj (tL tS : ℕ) :
    Set.InjOn (fun k => jHalf tL tS + 2 * k) ↑(Finset.range (Nat.min tL tS + 1)) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have h2 : 2 * a = 2 * b := Nat.add_left_cancel hab
  omega

/-- **Main theorem.** Recoupling preserves the number of states:
`∑_{J=|L-S|}^{L+S} (2J+1) = (2L+1)(2S+1)`, stated with doubled angular momenta. -/
theorem sum_identity (tL tS : ℕ) : coupledDimension tL tS = termDimension tL tS := by
  unfold coupledDimension JValues termDimension
  rw [Finset.sum_image (image_inj tL tS)]
  have hmain : (Finset.range (Nat.min tL tS + 1)).sum (fun k => jHalf tL tS + 2 * k + 1)
      = blockSum (jHalf tL tS) (Nat.min tL tS) := rfl
  rw [hmain, blockSum_eq]
  have hminmax : Nat.min tL tS ≤ Nat.max tL tS := min_le_max
  have hd : jHalf tL tS + Nat.min tL tS = Nat.max tL tS := by
    unfold jHalf
    exact Nat.sub_add_cancel hminmax
  have h1 : Nat.min tL tS * Nat.max tL tS = tL * tS := ls_min_mul_max tL tS
  have h2 : Nat.min tL tS + Nat.max tL tS = tL + tS := ls_min_add_max tL tS
  nlinarith [h1, h2, hd]

/-- The number of allowed `J` values is `2 min(L,S) + 1`. -/
theorem jCard (tL tS : ℕ) : (JValues tL tS).card = Nat.min tL tS + 1 := by
  unfold JValues
  rw [Finset.card_image_of_injOn (image_inj tL tS), Finset.card_range]

/-- Every allowed `J` satisfies `2J ≤ 2L + 2S`. -/
theorem j_le_sum {tL tS tJ : ℕ} (h : tJ ∈ JValues tL tS) : tJ ≤ tL + tS := by
  unfold JValues at h
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
  rw [Finset.mem_range] at hk
  have hk' : k ≤ Nat.min tL tS := by omega
  have hminmax : Nat.min tL tS ≤ Nat.max tL tS := min_le_max
  have hd : jHalf tL tS = Nat.max tL tS - Nat.min tL tS := rfl
  have h2 : Nat.max tL tS + Nat.min tL tS = tL + tS := by
    rw [Nat.add_comm]; exact ls_min_add_max tL tS
  unfold jHalf
  omega

/-- The `M_J` count of an integral level `J` is `2J + 1`. -/
theorem mStateCount_eq (tJ : ℕ) : mStateCount tJ = 2 * tJ + 1 := by
  unfold mStateCount mStates
  rw [Int.card_Icc]
  omega

/-- Kernel bridge: the canonical partition function of the term at `β = 1` and zero
level energies equals the multiplicity product `(2L+1)(2S+1)`. -/
theorem partition_eq_term (tL tS : ℕ) :
    (termLevels tL tS).partitionFunction = (termDimension tL tS : ℝ) := by
  unfold ChemLean.Kernel.DiscreteEnsemble.partitionFunction
    ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight termLevels termEnsemble
  simp

/-- Kernel bridge, coupled side: the same partition function equals the recoupled sum
`∑_J (2J+1)`; this is `sum_identity` transported to the kernel ensemble. -/
theorem partition_eq_coupled (tL tS : ℕ) :
    (termLevels tL tS).partitionFunction = (coupledDimension tL tS : ℝ) := by
  rw [partition_eq_term, sum_identity]

/-- Concrete `³P` term (`L = 1`, `S = 1`): `J = 0,1,2` with `1 + 3 + 5 = 9 = 3·3`. -/
theorem witness_tripletP :
    coupledDimension 2 2 = 9 ∧ termDimension 2 2 = 9 ∧ (JValues 2 2).card = 3 := by
  decide

/-- Concrete `²D` term (`L = 2`, `S = 1/2`): `J = 3/2, 5/2` with `4 + 6 = 10 = 5·2`. -/
theorem witness_doubletD :
    coupledDimension 4 1 = 10 ∧ termDimension 4 1 = 10 ∧ (JValues 4 1).card = 2 := by
  decide

/-- Concrete `¹S` term (`L = 0`, `S = 0`): a single `J = 0` level. -/
theorem witness_singletS :
    coupledDimension 0 0 = 1 ∧ termDimension 0 0 = 1 ∧ (JValues 0 0).card = 1 := by
  decide

end LS


/-!
# Russell–Saunders term structure: the packaged statement

`LS.Result tL tS` collects the LS-coupling degeneracy identity for a term with doubled
orbital and spin angular momenta `tL = 2L`, `tS = 2S`: the uncoupled magnetic-state count
`(2L+1)(2S+1)`, the number `2 min(L,S) + 1` of allowed `J` values, and the kernel
partition-function bridge at `β = 1`.
-/

namespace LS

/-- Bundled statement: recoupling preserves the number of magnetic states, the number of
allowed `J` values is `2 min(L,S) + 1`, and the kernel ensemble partition function of the
term reproduces the recoupled sum. -/
def Result (tL tS : ℕ) : Prop :=
  coupledDimension tL tS = termDimension tL tS ∧
  (JValues tL tS).card = Nat.min tL tS + 1 ∧
  (termLevels tL tS).partitionFunction = (coupledDimension tL tS : ℝ)

/-- The bundled statement holds for every pair of doubled angular momenta. -/
theorem Result_proof (tL tS : ℕ) : Result tL tS :=
  ⟨sum_identity tL tS, jCard tL tS, partition_eq_coupled tL tS⟩

end LS


/-!
# Russell–Saunders term structure: entry module

`LS.theory_summary` is the packaged form of the LS-coupling degeneracy identity.
-/

namespace LS

/-- Entry point: the Russell–Saunders degeneracy identity holds for all doubled orbital
and spin angular momenta `tL`, `tS`. -/
theorem theory_summary (tL tS : ℕ) : Result tL tS := Result_proof tL tS

end LS
