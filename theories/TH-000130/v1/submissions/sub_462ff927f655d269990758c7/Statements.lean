/-
  Card-level statements for TH-000130 (CBLYAP): complex-balanced equilibria and the
  logarithmic Lyapunov function of a mass-action network.

  Every declaration in `namespace CBLYAP.Card` restates one engine lemma of `Proofs`
  with all arguments explicit, so that downstream relation analysis sees the full
  hypotheses (positivity of the trajectory and of the reference equilibrium, and
  the pair-balance hypothesis on the reference state).
-/
import Proofs

namespace CBLYAP.Card

open CBLYAP

/-- **Card result (nonnegativity).** The logarithmic relative-entropy function
`V(c) = sum_i [c_i (log c_i - log c*_i - 1) + c*_i]` is nonnegative on the positive
orthant. -/
theorem lyapunov_nonneg_statement {n : ℕ} (cs c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hs : ∀ i, 0 < cs i) :
    0 ≤ lyapunov cs c :=
  lyapunov_nonneg hc hs

/-- **Card result (rigidity at equilibrium).** `V` vanishes exactly at the reference
state `c*`. -/
theorem lyapunov_eq_zero_statement {n : ℕ} (cs c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hs : ∀ i, 0 < cs i) :
    lyapunov cs c = 0 ↔ c = cs :=
  lyapunov_eq_zero_iff hc hs

/-- **Card result (Lyapunov function of the card).** On the positive orthant the
function `V(c) = sum_i [c_i (log c_i - log c*_i - 1) + c*_i]` is nonnegative, and it
vanishes exactly at the reference state `c*`. -/
theorem card_lyapunov {n : ℕ} (cs c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hs : ∀ i, 0 < cs i) :
    0 ≤ lyapunov cs c ∧ (lyapunov cs c = 0 ↔ c = cs) :=
  ⟨lyapunov_nonneg hc hs, lyapunov_eq_zero_iff hc hs⟩

/-- **Card result (line derivative).** Along the straight line `t ↦ c + t v` through a
positive state, the derivative of `V` at `t = 0` is `sum_i v_i log (c_i / c*_i)`. -/
theorem lyapunov_line_hasDerivAt {n : ℕ} (cs c v : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hs : ∀ i, 0 < cs i) :
    HasDerivAt (fun (t : ℝ) => lyapunov cs (fun i => c i + t * v i))
      (∑ i, v i * Real.log (c i / cs i)) 0 := by
  have h := lineHasDerivAt (cs := cs) (c := c) (v := v) hc hs
  have hfun : (fun (t : ℝ) => ∑ i, relEntropy (c i + t * v i) (cs i))
      = fun (t : ℝ) => lyapunov cs (fun i => c i + t * v i) := by
    funext t
    exact (lyapunov_apply t).symm
  rw [hfun] at h
  exact h

/-- **Card result (partial derivatives).** The directional derivative of `V` along the
`j`-th coordinate direction is `log (c_j / c*_j)`, i.e. `∂V/∂c_j = log (c_j / c*_j)`. -/
theorem partial_derivative {n : ℕ} (cs c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (hs : ∀ i, 0 < cs i) (j : Fin n) :
    HasDerivAt
      (fun (t : ℝ) => lyapunov cs (fun i => c i + t * (if i = j then (1 : ℝ) else 0)))
      (Real.log (c j / cs j)) 0 := by
  have h := lineHasDerivAt (cs := cs) (c := c)
    (v := fun i => if i = j then (1 : ℝ) else 0) hc hs
  have hsum : (∑ i, (if i = j then (1 : ℝ) else 0) * Real.log (c i / cs i))
      = Real.log (c j / cs j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  rw [hsum] at h
  exact h

/-- **Card result (dissipation sign).** For a network with pair-balanced reference
state `c*`, the logarithmic derivative of `V` along the mass-action velocity field is
nonpositive. -/
theorem dissipation_nonpos_statement {n m : ℕ} (N : MassActionNetwork n m)
    (cs c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (hcs : ∀ i, 0 < cs i)
    (hbal : N.PairBalanced cs) :
    ∑ i, N.velocity c i * Real.log (c i / cs i) ≤ 0 :=
  N.dissipation_nonpos hc hcs hbal

/-- **Card result (rigidity of dissipation).** The dissipation vanishes exactly on the
set where the mass-action velocity vanishes, i.e. on the set of equilibria. -/
theorem dissipation_eq_zero_statement {n m : ℕ} (N : MassActionNetwork n m)
    (cs c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (hcs : ∀ i, 0 < cs i)
    (hbal : N.PairBalanced cs) :
    (∑ i, N.velocity c i * Real.log (c i / cs i) = 0) ↔ N.velocity c = 0 :=
  N.dissipation_eq_zero_iff hc hcs hbal

/-- **Card result (complex-balance log identity).** The logarithmic driving force of a
reaction, contracted with the stoichiometric vector, equals minus the difference of the
forward/reverse flux log-ratios relative to the balanced state. -/
theorem stoich_dot_log_statement {n m : ℕ} (N : MassActionNetwork n m) (r : Fin m)
    (cs c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (hcs : ∀ i, 0 < cs i) :
    ∑ i, (N.netStoichiometry r).coeff i * Real.log (c i / cs i)
      = -((Real.log (N.forwardFlux c r) - Real.log (N.reverseFlux c r))
          - (Real.log (N.forwardFlux cs r) - Real.log (N.reverseFlux cs r))) :=
  N.stoich_dot_log r hc hcs

/-! ### Nontriviality witnesses -/

/-- The single-species instance `c = 2`, `c* = 1` gives `V = 2 log 2 - 1`, so the
nonnegativity statement is not vacuous. -/
example : lyapunov (fun (_ : Fin 1) => (1 : ℝ)) (fun _ => 2) = 2 * Real.log 2 - 1 := by
  rw [lyapunov, Fin.sum_univ_one, relEntropy, Real.log_one]
  ring

/-- The nonnegativity statement is instantiated at a non-equilibrium point. -/
example : 0 ≤ lyapunov (fun (_ : Fin 1) => (1 : ℝ)) (fun _ => 2) :=
  lyapunov_nonneg (fun _ => by norm_num) (fun _ => by norm_num)

end CBLYAP.Card
