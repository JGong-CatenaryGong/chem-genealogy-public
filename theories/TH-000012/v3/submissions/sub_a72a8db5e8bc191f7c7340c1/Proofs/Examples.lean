/-
  Theory TH-000012 — Smoluchowski Diffusion (Smoluchowski 扩散理论)
  Proofs/Examples module: concrete non-triviality witnesses.

  These are checks on the card-level results, not new theory:
  * `zeroCurrentWitness` — with D=1, β=1, V=0, p=1, the current at x=0 is 0,
    so the zero-current side of the equivalence is satisfiable;
  * `nonzeroCurrentWitness` — with D=1, β=1, V=0, p=exp, the current at x=0
    is -1, so the condition is not vacuous: not every configuration has zero
    current;
  * `nonzeroDetailedBalanceWitness` — the same configuration violates the
    local detailed-balance condition;
  * `boltzmannCurrentWitness` — with β=1, V(y)=y, D=2, the Boltzmann-form
    density exp(-V) gives zero current at x=0, exhibiting the chain-rule
    local detailed-balance condition in a non-constant, non-trivial case.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic
import Mathlib.Tactic.NormNum

namespace Smoluchowski

/-! ### Satisfiability of zero current / 零电流的可满足性 -/

/-- At $D=1$, $\beta=1$, $V\equiv0$, $p\equiv1$, the current at $x=0$
vanishes. -/
theorem zeroCurrentWitness :
    current 1 1 (fun _ => (1 : ℝ)) (fun _ => 0) 0 = 0 := by
  rw [current_eq_smoluchowski]
  simp

/-! ### Non-vacuity: a nonzero current / 非平凡性：非零电流 -/

/-- At $D=1$, $\beta=1$, $V\equiv0$, $p(y)=e^y$, the current at $x=0$ is
$-1$: the density gradient produces a nonzero diffusive flux. -/
theorem nonzeroCurrentWitness :
    current 1 1 Real.exp (fun _ => 0) 0 = -1 := by
  rw [current_eq_smoluchowski]
  simp [Real.deriv_exp]

/-- The same configuration has strictly nonzero current. -/
theorem nonzeroCurrentWitness_ne_zero :
    current 1 1 Real.exp (fun _ => 0) 0 ≠ 0 := by
  rw [nonzeroCurrentWitness]
  norm_num

/-- The same configuration violates the local detailed-balance condition:
$p'(0)+\beta p(0)V'(0)=1\neq0$. -/
theorem nonzeroDetailedBalanceWitness :
    ¬ localDetailedBalance 1 Real.exp (fun _ => 0) 0 := by
  unfold localDetailedBalance
  simp [Real.deriv_exp]

/-! ### Boltzmann-form witness / Boltzmann 形式见证 -/

/-- With $\beta=1$, $V(y)=y$, $D=2$, the Boltzmann-form density $e^{-y}$
satisfies the local detailed-balance condition at $x=0$, hence carries zero
current there. -/
theorem boltzmannCurrentWitness :
    current 2 1 (boltzmannDensity 1 (fun y => y)) (fun y => y) 0 = 0 := by
  rw [current_eq_smoluchowski, boltzmann_localDetailedBalance 1 (fun y => y) 0
    (by norm_num) (by fun_prop), mul_zero]

end Smoluchowski
