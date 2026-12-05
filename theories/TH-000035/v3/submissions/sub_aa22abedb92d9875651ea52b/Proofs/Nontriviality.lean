/-
  Quantum Yield (TH-000035) — nontriviality / non-vacuity checks.

  These are genuine checks (numeric evaluation of finite sums, a
  counterexample showing the strict-positivity hypothesis is load-bearing,
  and a kernel-bridge witness), not mere definitional unfoldings.
-/
import Proofs.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace QuantumYield

/-- Concrete two-channel network: rates $k_0=1$, $k_1=2$, total rate $3$. -/
noncomputable def twoChannel : ParallelDecayNetwork (Fin 2) where
  rate := fun i => (i.val : ℝ) + 1
  rate_nonneg := by intro i; positivity
  total_pos := by norm_num [totalRate, Fin.sum_univ_two]

/-- Both rates of `twoChannel` are strictly positive, so the kernel bridge
    premise is satisfiable (non-vacuous). -/
theorem twoChannel_rate_pos : ∀ i : Fin 2, 0 < twoChannel.rate i := by
  intro i
  simp only [twoChannel]
  positivity

/-- Numerical witness: the two yields are $1/3$ and $2/3$, hence distinct;
    the model is inhabited and the yields are not all equal. -/
theorem witness_two_channels :
    quantumYield twoChannel 0 = (1 : ℝ) / 3 ∧
    quantumYield twoChannel 1 = (2 : ℝ) / 3 ∧
    quantumYield twoChannel 0 ≠ quantumYield twoChannel 1 := by
  norm_num [quantumYield, totalRate, twoChannel, Fin.sum_univ_two]

/-- Numerical conservation check for the concrete network, independent of the
    main theorem (evaluated by `norm_num` over `Fin 2`). -/
theorem witness_conservation_concrete :
    (∑ i : Fin 2, quantumYield twoChannel i) = 1 := by
  rw [Fin.sum_univ_two]
  norm_num [quantumYield, totalRate, twoChannel, Fin.sum_univ_two]

/-- Strict interior bounds in the concrete network: both yields lie strictly
    between zero and one. -/
theorem witness_yield_interior :
    0 < quantumYield twoChannel 0 ∧ quantumYield twoChannel 0 < 1 ∧
    0 < quantumYield twoChannel 1 ∧ quantumYield twoChannel 1 < 1 := by
  norm_num [quantumYield, totalRate, twoChannel, Fin.sum_univ_two]

/-- The strict-positivity hypothesis on the total rate is load-bearing: without
    it the same algebraic expression fails (all rates zero, total zero). -/
theorem conservation_requires_positive_total :
    ¬ (∀ {ι : Type} [Fintype ι] (k : ι → ℝ),
        (∀ i, 0 ≤ k i) → (∑ i : ι, k i / (∑ j : ι, k j)) = 1) := by
  intro h
  have hbad := h (ι := Fin 1) (fun _ => (0 : ℝ)) (by intro i; norm_num)
  norm_num [Fin.sum_univ_one] at hbad

/-- Kernel-bridge witness: the concrete network satisfies the strict-positivity
    bridge premise, its yields coincide with kernel probabilities, and the
    kernel's normalisation theorem applies. -/
theorem witness_kernel_bridge :
    quantumYield twoChannel 0 = (toEnsemble twoChannel twoChannel_rate_pos).prob 0 ∧
    (∑ i : Fin 2, quantumYield twoChannel i) = 1 := by
  constructor
  · exact quantumYield_eq_ensemble_prob twoChannel twoChannel_rate_pos 0
  · exact sum_quantumYield_eq_one_via_kernel twoChannel twoChannel_rate_pos

end QuantumYield
