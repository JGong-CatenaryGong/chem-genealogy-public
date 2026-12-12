/-
  `Proofs.lean`：关系命题的证明。 / Proofs of the relation statements.
-/
import Statements

noncomputable section

namespace ChemRelation

/-! ## ① 桥接恒等 / Bridge identity -/

theorem twoChannel_eq_exchange : twoChannelStatement := by
  intro k ne nm
  simp [twoChannel, exchange, MANLEY.cascade]

theorem exchange_moves : exchangeMovesStatement := by
  intro k ne nm hk h
  have h1 : (ne - k : ℤ) = ne := by
    simpa [exchange] using congrArg Prod.fst h
  omega

theorem count_invariant : countInvariantStatement := by
  intro k ne nm
  have h := (MANLEY.cascade_invariants k ne 0 nm).1
  simpa [exchangeSum, exchange, MANLEY.cascade] using h

theorem fraction_shift : fractionShiftStatement := by
  intro k ne nm hden
  have h : ((ne : ℝ) - (k : ℝ)) + ((nm : ℝ) + (k : ℝ)) = (ne : ℝ) + (nm : ℝ) := by ring
  simp only [excitedFraction, exchange]
  push_cast
  rw [h]
  field_simp
  ring

/-! ## ② 左理论的对应物 / The left side's counterparts -/

theorem jc_population : jcPopulationStatement := by
  intro g n t
  exact JC.prob_sum g n t

theorem jc_splitting : jcSplittingStatement := by
  intro hbar g n hhbar hg
  exact (JC.dressed_splitting hbar g n hhbar hg).2.2

/-! ## ③ 能量账 / Energy bookkeeping -/

theorem energy_neutrality : energyNeutralityStatement := by
  intro w k
  simp [exchangeEnergy]

theorem mismatch_energy : mismatchEnergyStatement := by
  intro wAtom wMode k hk hne
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hs : wMode - wAtom ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  simp only [exchangeEnergy]
  exact mul_ne_zero hs hk'

/-! ## ④ 主结果与见证 / Main result and witness -/

theorem excitation_exchange_composes (k : ℤ) (ne nm : ℤ) (hbar g : ℝ) (n : ℕ) (t : ℝ) :
    Result k ne nm hbar g n t := by
  intro hk hden hhbar hg
  exact ⟨twoChannel_eq_exchange k ne nm, exchange_moves k ne nm (ne_of_gt hk),
    count_invariant k ne nm, fraction_shift k ne nm (ne_of_gt hden),
    jc_population g n t, jc_splitting hbar g n (ne_of_gt hhbar) hg,
    JC.splitting_pos hbar g hhbar hg n⟩

theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [twoChannel, MANLEY.cascade]
  · simp [exchangeSum, exchange]
  · simp [excitedFraction, exchange]
    norm_num
  · simp [JC.spectralSplitting, JC.couplingEnergy, JC.rabiFreq, Real.sqrt_one]
    norm_num

end ChemRelation
