/-
  Quantum Yield (TH-000035) — core proofs.

  Main declaration: `QuantumYield.quantum_yield_theorem`.

  Proof structure (closed proofs only):
    1. `sum_quantumYield_eq_one` — distribute the common denominator over the
       finite sum and cancel it using `mul_inv_cancel₀` and strict positivity of
       the total rate; this is real algebra over a Finset, not a definitional
       unfolding.
    2. `rate_le_totalRate` — `Finset.single_le_sum` applied to the card's
       nonnegativity hypothesis, giving the bound on each individual yield.
    3. `quantumYield_pos_iff` — strict positivity of a quotient by a positive
       denominator.
    4. `sum_yields_eq_one_of_rates` — unpacking theorem: the network structure
       hides no extra hypothesis.
    5. `toEnsemble` and the bridge theorems — conditional reuse of the shared
       kernel's `DiscreteEnsemble` normalised probabilities, requiring strictly
       positive rates (an extra, explicitly declared bridge premise).
-/
import Statements
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace QuantumYield

/-! ### Conservation identity -/

/-- **Conservation identity**: $\sum_i \Phi_i = 1$ for the declared parallel
    first-order network. -/
theorem sum_quantumYield_eq_one {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι) :
    (∑ i : ι, quantumYield N i) = 1 := by
  unfold quantumYield
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  simpa [totalRate] using (mul_inv_cancel₀ (ne_of_gt (totalRate_pos N)))

/-- **Unpacking theorem**: with the card's hypotheses as explicit arguments and
    no structure, the same identity holds.  Confirms the structure carries no
    hidden premises. -/
theorem sum_yields_eq_one_of_rates {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (hk : ∀ i, 0 ≤ k i) (htot : 0 < ∑ i : ι, k i) :
    (∑ i : ι, k i / (∑ j : ι, k j)) = 1 := by
  let N : ParallelDecayNetwork ι :=
    { rate := k, rate_nonneg := hk, total_pos := htot }
  simpa [quantumYield, totalRate, N] using (sum_quantumYield_eq_one N)

theorem yieldConservationStatement : YieldConservationStatement := by
  intro ι hι N
  exact sum_quantumYield_eq_one N

/-! ### Consequences of nonnegativity -/

/-- Each channel rate is at most the total rate, because all other channels
    have nonnegative rates. -/
theorem rate_le_totalRate {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (i : ι) : N.rate i ≤ totalRate N := by
  classical
  simpa [totalRate] using
    (Finset.single_le_sum (s := (Finset.univ : Finset ι)) (f := N.rate)
      (fun j _ => N.rate_nonneg j) (Finset.mem_univ i))

/-- Each yield is nonnegative. -/
theorem quantumYield_nonneg {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (i : ι) : 0 ≤ quantumYield N i := by
  unfold quantumYield
  exact div_nonneg (N.rate_nonneg i) (le_of_lt (totalRate_pos N))

/-- Each yield is at most one: the nonnegativity hypothesis of the card is
    load-bearing here. -/
theorem quantumYield_le_one {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (i : ι) : quantumYield N i ≤ 1 := by
  have hle := rate_le_totalRate N i
  have htot := totalRate_pos N
  unfold quantumYield
  have h := div_le_div_of_nonneg_right hle (le_of_lt htot)
  simpa [div_self (ne_of_gt htot)] using h

/-- Strict positivity of a yield is equivalent to strict positivity of the
    corresponding channel rate. -/
theorem quantumYield_pos_iff {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (i : ι) : 0 < quantumYield N i ↔ 0 < N.rate i := by
  unfold quantumYield
  exact div_pos_iff_of_pos_right (totalRate_pos N)

theorem yieldBoundsStatement : YieldBoundsStatement := by
  intro ι hι N i
  exact ⟨quantumYield_nonneg N i, quantumYield_le_one N i⟩

theorem yieldPositivityStatement : YieldPositivityStatement := by
  intro ι hι N i
  exact quantumYield_pos_iff N i

/-! ### Primary declaration -/

/-- **Primary declaration.**  Card-level statement of quantum-yield
    conservation, proved from explicit card hypotheses. -/
theorem quantum_yield_theorem : QuantumYieldStatement := by
  intro ι hι N
  constructor
  · exact sum_quantumYield_eq_one N
  constructor
  · intro i
    exact ⟨quantumYield_nonneg N i, quantumYield_le_one N i⟩
  · intro i
    exact quantumYield_pos_iff N i

/-! ### Conditional bridge to the shared kernel's discrete ensemble -/

/-- Kernel `DiscreteEnsemble` requires strictly positive degeneracies, so the
    bridge is available only for networks whose every rate is strictly positive.
    `energy := 0`, `degeneracy := rate`, `beta := 1` make the Boltzmann weight
    equal to the channel rate. -/
noncomputable def toEnsemble {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (hpos : ∀ i, 0 < N.rate i) : ChemLean.Kernel.DiscreteEnsemble ι where
  energy := fun _ => 0
  degeneracy := N.rate
  degeneracy_pos := hpos
  beta := 1
  beta_pos := by norm_num
  nonempty := index_nonempty N

theorem toEnsemble_boltzmannWeight {ι : Type*} [Fintype ι] (N : ParallelDecayNetwork ι)
    (hpos : ∀ i, 0 < N.rate i) (i : ι) :
    (toEnsemble N hpos).boltzmannWeight i = N.rate i := by
  simp [toEnsemble, ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight]

theorem toEnsemble_partitionFunction {ι : Type*} [Fintype ι]
    (N : ParallelDecayNetwork ι) (hpos : ∀ i, 0 < N.rate i) :
    (toEnsemble N hpos).partitionFunction = totalRate N := by
  unfold ChemLean.Kernel.DiscreteEnsemble.partitionFunction totalRate
  apply Finset.sum_congr rfl
  intro i hi
  exact toEnsemble_boltzmannWeight N hpos i

/-- Under the strict-positivity bridge premise the declared quantum yield is
    exactly the kernel's normalised Boltzmann probability. -/
theorem quantumYield_eq_ensemble_prob {ι : Type*} [Fintype ι]
    (N : ParallelDecayNetwork ι) (hpos : ∀ i, 0 < N.rate i) (i : ι) :
    quantumYield N i = (toEnsemble N hpos).prob i := by
  unfold quantumYield ChemLean.Kernel.DiscreteEnsemble.prob
  rw [toEnsemble_boltzmannWeight N hpos i, toEnsemble_partitionFunction N hpos]

/-- Conservation via the shared kernel's `sum_prob_eq_one` (conditional on the
    bridge premise). -/
theorem sum_quantumYield_eq_one_via_kernel {ι : Type*} [Fintype ι]
    (N : ParallelDecayNetwork ι) (hpos : ∀ i, 0 < N.rate i) :
    (∑ i : ι, quantumYield N i) = 1 := by
  calc
    (∑ i : ι, quantumYield N i) = ∑ i : ι, (toEnsemble N hpos).prob i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact quantumYield_eq_ensemble_prob N hpos i
    _ = 1 := (toEnsemble N hpos).sum_prob_eq_one

end QuantumYield
