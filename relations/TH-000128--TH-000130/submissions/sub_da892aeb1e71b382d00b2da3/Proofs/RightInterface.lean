/-
  Relation artifact — RIGHT interface copy.
  Source: theory_no TH-000130 ("Complex-Balanced Equilibria and the
  Logarithmic Lyapunov Function"), version 1, submission_id
  sub_462ff927f655d269990758c7.

  Declarations are copied verbatim from the accepted formalization
  (Definitions.lean + Proofs.lean + Statements.lean).  Only the import block
  has been hoisted to the top of this file, as required by the fixed relation
  layout; module boundaries are marked with `/-! ## ---- ... ---- -/`
  comments.  Declaration names, statements and namespaces are unchanged.
  Namespace: `CBLYAP`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ChemLean.Kernel.Kinetics
import ChemLean.Kernel.Stoichiometry

/-! ## ---- begin source module Definitions.lean ---- -/

/-
  ChemLean formalization artifact — TH-000130
  "Complex-Balanced Equilibria and the Logarithmic Lyapunov Function" (CBLYAP)

  Model: a pair-refined reversible mass-action network on `Fin n` species with `Fin m`
  reaction pairs.  Each flux is written in log-linear (mass-action) form
  `R = k * prod_i c_i ^ a_i`, represented as `exp (log k + sum_i a_i * log c_i)` so that
  log-ratio identities (the algebraic core of complex balance) are provable.
-/

namespace CBLYAP

open Finset

/-- Logarithmic relative-entropy summand `x * (log x - log xs - 1) + xs`, the `i`-th term
of the Lyapunov function of the card.  It is nonnegative on the positive orthant and
vanishes exactly at `x = xs`. -/
noncomputable def relEntropy (x xs : ℝ) : ℝ := x * (Real.log x - Real.log xs - 1) + xs

/-- The logarithmic Lyapunov function
`V(c) = sum_i [c_i (log c_i - log c_i^* - 1) + c_i^*]` of the card. -/
noncomputable def lyapunov {n : ℕ} (cs c : Fin n → ℝ) : ℝ :=
  ∑ i, relEntropy (c i) (cs i)

/-- Mass-action flux in log-linear form, `R = exp (log k + sum_i a_i log c_i)`. -/
noncomputable def flux {n : ℕ} (k : ℝ) (a c : Fin n → ℝ) : ℝ :=
  Real.exp (Real.log k + ∑ i, a i * Real.log (c i))

/-- A reversible mass-action network refined into reaction pairs: reaction `r` carries
forward rate constant `kForward r`, reverse rate constant `kReverse r`, and the source /
target exponent vectors `expForward r` / `expReverse r` (kinetic orders). -/
structure MassActionNetwork (n m : ℕ) where
  /-- Forward rate constant of each reaction pair. -/
  kForward : Fin m → ℝ
  /-- Reverse rate constant of each reaction pair. -/
  kReverse : Fin m → ℝ
  /-- Kinetic-order vector of the forward reaction. -/
  expForward : Fin m → Fin n → ℝ
  /-- Kinetic-order vector of the reverse reaction. -/
  expReverse : Fin m → Fin n → ℝ
  /-- Positivity of the forward rate constants. -/
  kForward_pos : ∀ r, 0 < kForward r
  /-- Positivity of the reverse rate constants. -/
  kReverse_pos : ∀ r, 0 < kReverse r

namespace MassActionNetwork

variable {n m : ℕ} (N : MassActionNetwork n m)

/-- Forward mass-action flux vector `R^+_r(c)`. -/
noncomputable def forwardFlux (c : Fin n → ℝ) : Fin m → ℝ :=
  fun r => CBLYAP.flux (N.kForward r) (N.expForward r) c

/-- Reverse mass-action flux vector `R^-_r(c)`. -/
noncomputable def reverseFlux (c : Fin n → ℝ) : Fin m → ℝ :=
  fun r => CBLYAP.flux (N.kReverse r) (N.expReverse r) c

/-- Net stoichiometric vector of reaction pair `r`, as the kernel's
`ChemLean.Kernel.ReactionStoichiometry` (products positive, reactants negative). -/
def netStoichiometry (r : Fin m) : ChemLean.Kernel.ReactionStoichiometry (Fin n) where
  coeff := fun i => N.expReverse r i - N.expForward r i

/-- Mass-action velocity field `c_dot_i = sum_r (R^+_r - R^-_r) * nu_{r,i}`. -/
noncomputable def velocity (c : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ r, (N.forwardFlux c r - N.reverseFlux c r) * (N.netStoichiometry r).coeff i

/-- Pair balance at the reference state `cs`: every reaction pair is individually in
balance, `R^+_r(cs) = R^-_r(cs)`.  For a pair-refined network this is exactly the
complex-balance (detailed-balance) condition at `cs`. -/
def PairBalanced (cs : Fin n → ℝ) : Prop := ∀ r, N.forwardFlux cs r = N.reverseFlux cs r

end MassActionNetwork

end CBLYAP

/-! ## ---- end source module Definitions.lean ---- -/

/-! ## ---- begin source module Proofs.lean ---- -/

/-
  Engine lemmas for TH-000130 (CBLYAP): relative entropy, mass-action log-linear fluxes,
  the log-ratio identity behind complex balance, and the dissipation identity.
-/

namespace CBLYAP

open Finset

variable {n m : ℕ}

/-! ### Mass-action fluxes -/

/-- Every mass-action flux is strictly positive. -/
lemma flux_pos {k : ℝ} {a c : Fin n → ℝ} (hc : ∀ i, 0 < c i) : 0 < flux k a c :=
  Real.exp_pos _

/-- The log-linear form of the flux: `log R = log k + sum_i a_i log c_i`. -/
lemma log_flux {k : ℝ} {a c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    Real.log (flux k a c) = Real.log k + ∑ i, a i * Real.log (c i) := by
  rw [flux, Real.log_exp]

/-! ### The relative-entropy summand -/

/-- Rewriting the summand through the ratio `t = x / xs`. -/
lemma relEntropy_eq {x xs : ℝ} (hx : x ≠ 0) (hs : xs ≠ 0) :
    relEntropy x xs = xs * ((x / xs) * Real.log (x / xs) - x / xs + 1) := by
  rw [relEntropy, Real.log_div hx hs]
  field_simp

/-- `t log t - t + 1 >= 0` for `t > 0`. -/
lemma mul_log_sub_self_add_one_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ t * Real.log t - t + 1 := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have h1 : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h1
  have h2 : 1 - t⁻¹ ≤ Real.log t := by linarith
  have h3 : t * (1 - t⁻¹) ≤ t * Real.log t := mul_le_mul_of_nonneg_left h2 (le_of_lt ht)
  have h4 : t * (1 - t⁻¹) = t - 1 := by
    field_simp
  linarith

/-- Strict version: `t log t - t + 1 > 0` for `t > 0`, `t != 1`. -/
lemma mul_log_sub_self_add_one_pos {t : ℝ} (ht : 0 < t) (hne : t ≠ 1) :
    0 < t * Real.log t - t + 1 := by
  have htinv : t⁻¹ ≠ 1 := by
    intro h
    apply hne
    rw [← inv_inv t, h, inv_one]
  have h1 : Real.log t⁻¹ < t⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr ht) htinv
  rw [Real.log_inv] at h1
  have h2 : 1 - t⁻¹ < Real.log t := by linarith
  have h3 : t * (1 - t⁻¹) < t * Real.log t := mul_lt_mul_of_pos_left h2 ht
  have h4 : t * (1 - t⁻¹) = t - 1 := by
    field_simp
  linarith

/-- Nonnegativity of each summand on the positive orthant. -/
theorem relEntropy_nonneg {x xs : ℝ} (hx : 0 < x) (hs : 0 < xs) :
    0 ≤ relEntropy x xs := by
  rw [relEntropy_eq (ne_of_gt hx) (ne_of_gt hs)]
  have ht : 0 < x / xs := div_pos hx hs
  exact mul_nonneg (le_of_lt hs) (mul_log_sub_self_add_one_nonneg ht)

/-- Each summand vanishes exactly at `c = c*`. -/
theorem relEntropy_eq_zero_iff {x xs : ℝ} (hx : 0 < x) (hs : 0 < xs) :
    relEntropy x xs = 0 ↔ x = xs := by
  have hxs0 : xs ≠ 0 := ne_of_gt hs
  constructor
  · intro h
    rw [relEntropy_eq (ne_of_gt hx) hxs0] at h
    have ht : 0 < x / xs := div_pos hx hs
    have hzero : (x / xs) * Real.log (x / xs) - x / xs + 1 = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hxs0
      · exact h'
    by_contra hne
    have htne : x / xs ≠ 1 := by
      intro h1
      apply hne
      field_simp at h1
      linarith
    have hstrict := mul_log_sub_self_add_one_pos ht htne
    linarith
  · intro h
    rw [h, relEntropy]
    ring

/-- Gradient of the summand: `d/dx [x (log x - log x* - 1) + x*] = log (x / x*)`. -/
theorem hasDerivAt_relEntropy {x xs : ℝ} (hx : 0 < x) (hs : 0 < xs) :
    HasDerivAt (fun y => relEntropy y xs) (Real.log (x / xs)) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hinner : HasDerivAt (fun y : ℝ => Real.log y - Real.log xs - 1) x⁻¹ x :=
    ((Real.hasDerivAt_log hx0).sub_const (Real.log xs)).sub_const 1
  have hmul : HasDerivAt (fun y : ℝ => y * (Real.log y - Real.log xs - 1))
      (1 * (Real.log x - Real.log xs - 1) + x * x⁻¹) x :=
    (hasDerivAt_id x).mul hinner
  have key : HasDerivAt (fun y => relEntropy y xs)
      (1 * (Real.log x - Real.log xs - 1) + x * x⁻¹) x := by
    have hfin := hmul.const_add xs
    simpa [relEntropy, add_comm, mul_comm] using hfin
  convert key using 1
  rw [Real.log_div hx0 (ne_of_gt hs)]
  field_simp
  ring

/-- Diagonal Hessian entry: `d/dx log (x / x*) = 1 / x > 0`. -/
theorem hasDerivAt_log_ratio {x xs : ℝ} (hx : 0 < x) (hs : 0 < xs) :
    HasDerivAt (fun y => Real.log (y / xs)) (1 / x) x := by
  have hlin : HasDerivAt (fun y : ℝ => y / xs) (1 / xs) x := by
    simpa using (hasDerivAt_id x).div_const xs
  have hpos : 0 < x / xs := div_pos hx hs
  have hlog : HasDerivAt Real.log ((x / xs)⁻¹) (x / xs) := Real.hasDerivAt_log (ne_of_gt hpos)
  have hcomp := hlog.comp x hlin
  have hval : ((x / xs)⁻¹ * (1 / xs)) = 1 / x := by
    field_simp
  rw [hval] at hcomp
  exact hcomp

/-- The diagonal Hessian entry is strictly positive. -/
theorem hessian_pos {x : ℝ} (hx : 0 < x) : 0 < 1 / x := by positivity

/-- `V` is nonnegative on the positive orthant. -/
theorem lyapunov_nonneg {cs c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hs : ∀ i, 0 < cs i) :
    0 ≤ lyapunov cs c := by
  rw [lyapunov]
  exact Finset.sum_nonneg fun i _ => relEntropy_nonneg (hc i) (hs i)

/-- `V` vanishes exactly at the equilibrium `cs`. -/
theorem lyapunov_eq_zero_iff {cs c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hs : ∀ i, 0 < cs i) :
    lyapunov cs c = 0 ↔ c = cs := by
  constructor
  · intro h
    rw [lyapunov] at h
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ relEntropy (c i) (cs i) :=
      fun i _ => relEntropy_nonneg (hc i) (hs i)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h
    funext i
    exact (relEntropy_eq_zero_iff (hc i) (hs i)).mp (hz i (Finset.mem_univ i))
  · intro h
    rw [h, lyapunov]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [relEntropy]
    ring

/-- Derivative of the Lyapunov function along a straight line through `c` with
direction `v`, at time zero: `sum_i v_i log (c_i / c*_i)`. -/
lemma lyapunov_apply {cs c v : Fin n → ℝ} (t : ℝ) :
    lyapunov cs (fun i => c i + t * v i) = ∑ i, relEntropy (c i + t * v i) (cs i) := rfl

theorem lineHasDerivAt {cs c v : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hs : ∀ i, 0 < cs i) :
    HasDerivAt (fun (t : ℝ) => ∑ i, relEntropy (c i + t * v i) (cs i))
      (∑ i, v i * Real.log (c i / cs i)) 0 := by
  have hterm : ∀ i : Fin n, HasDerivAt (fun (t : ℝ) => relEntropy (c i + t * v i) (cs i))
      (v i * Real.log (c i / cs i)) 0 := by
    intro i
    have hc0 : c i + 0 * v i = c i := by ring
    have hline : HasDerivAt (fun t : ℝ => c i + t * v i) (v i) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t * v i) (1 * v i) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (v i)
      have h2 : HasDerivAt (fun t : ℝ => c i + t * v i) (1 * v i) 0 := h1.const_add (c i)
      simpa using h2
    have hne : (c i + 0 * v i) ≠ 0 := by rw [hc0]; exact ne_of_gt (hc i)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (c i + t * v i))
        (v i / (c i + 0 * v i)) 0 := hline.log hne
    have hsub : HasDerivAt (fun t : ℝ => Real.log (c i + t * v i) - Real.log (cs i) - 1)
        (v i / (c i + 0 * v i)) 0 := (hlog.sub_const (Real.log (cs i))).sub_const 1
    have hmul : HasDerivAt
        (fun t : ℝ => (c i + t * v i) * (Real.log (c i + t * v i) - Real.log (cs i) - 1))
        (v i * (Real.log (c i + 0 * v i) - Real.log (cs i) - 1)
          + (c i + 0 * v i) * (v i / (c i + 0 * v i))) 0 := hline.mul hsub
    have hfin := hmul.const_add (cs i)
    have hci : c i ≠ 0 := ne_of_gt (hc i)
    have hc1 : c i * (v i / c i) = v i := by
      rw [← mul_div_assoc, mul_comm (c i) (v i), mul_div_assoc, div_self hci, mul_one]
    have hval : v i * (Real.log (c i) - Real.log (cs i) - 1) + c i * (v i / c i)
        = v i * Real.log (c i / cs i) := by
      rw [hc1, Real.log_div (ne_of_gt (hc i)) (ne_of_gt (hs i))]
      ring
    simpa [relEntropy, hc0, hval] using hfin
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin n))) (fun i _ => hterm i)
  have hfun : (∑ i, (fun t : ℝ => relEntropy (c i + t * v i) (cs i)))
      = fun t : ℝ => ∑ i, relEntropy (c i + t * v i) (cs i) := by
    funext t
    rw [Finset.sum_apply]
  rw [hfun] at hsum
  exact hsum

/-! ### The dissipation identity -/

namespace MassActionNetwork

variable (N : MassActionNetwork n m)

/-- Positivity of the forward fluxes on the positive orthant. -/
lemma forwardFlux_pos {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (r : Fin m) :
    0 < N.forwardFlux c r := flux_pos hc

/-- Positivity of the reverse fluxes on the positive orthant. -/
lemma reverseFlux_pos {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (r : Fin m) :
    0 < N.reverseFlux c r := flux_pos hc

/-- Log-ratio of a reaction pair,
`log R^+_r - log R^-_r = (log k^+_r - log k^-_r) + sum_i (a^+_i - a^-_i) log c_i`. -/
lemma logFluxRatio {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (r : Fin m) :
    Real.log (N.forwardFlux c r) - Real.log (N.reverseFlux c r)
      = (Real.log (N.kForward r) - Real.log (N.kReverse r))
        + ∑ i, (N.expForward r i - N.expReverse r i) * Real.log (c i) := by
  have h1 := log_flux (k := N.kForward r) (a := N.expForward r) (c := c) hc
  have h2 := log_flux (k := N.kReverse r) (a := N.expReverse r) (c := c) hc
  have h1e : N.forwardFlux c r = flux (N.kForward r) (N.expForward r) c := rfl
  have h2e : N.reverseFlux c r = flux (N.kReverse r) (N.expReverse r) c := rfl
  rw [h1e, h2e, h1, h2]
  have hsplit : (Real.log (N.kForward r) + ∑ i, N.expForward r i * Real.log (c i))
        - (Real.log (N.kReverse r) + ∑ i, N.expReverse r i * Real.log (c i))
      = (Real.log (N.kForward r) - Real.log (N.kReverse r))
        + (∑ i, N.expForward r i * Real.log (c i) - ∑ i, N.expReverse r i * Real.log (c i)) := by
    ring
  rw [hsplit, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Solving the log-ratio identity for the weighted sum of logarithms at `c`. -/
lemma fluxLogSum {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (r : Fin m) :
    ∑ i, (N.expForward r i - N.expReverse r i) * Real.log (c i)
      = (Real.log (N.forwardFlux c r) - Real.log (N.reverseFlux c r))
        - (Real.log (N.kForward r) - Real.log (N.kReverse r)) := by
  have h := N.logFluxRatio hc r
  linarith

/-- The stoichiometric pairing of the gradient with the reaction direction equals minus the
log-ratio of that pair, taken relative to the reference state `cs`. -/
lemma stoich_dot_log (r : Fin m) {cs c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (hcs : ∀ i, 0 < cs i) :
    ∑ i, (N.netStoichiometry r).coeff i * Real.log (c i / cs i)
      = -((Real.log (N.forwardFlux c r) - Real.log (N.reverseFlux c r))
          - (Real.log (N.forwardFlux cs r) - Real.log (N.reverseFlux cs r))) := by
  have hneg : ∀ d : Fin n → ℝ,
      ∑ i, (N.netStoichiometry r).coeff i * Real.log (d i)
        = - ∑ i, (N.expForward r i - N.expReverse r i) * Real.log (d i) := by
    intro d
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc' : (N.netStoichiometry r).coeff i = N.expReverse r i - N.expForward r i := rfl
    rw [hc']
    ring
  have hsplit : ∑ i, (N.netStoichiometry r).coeff i * Real.log (c i / cs i)
      = ∑ i, (N.netStoichiometry r).coeff i * Real.log (c i)
        - ∑ i, (N.netStoichiometry r).coeff i * Real.log (cs i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (ne_of_gt (hc i)) (ne_of_gt (hcs i))]
    ring
  rw [hsplit, hneg c, hneg cs, N.fluxLogSum hc r, N.fluxLogSum hcs r]
  ring

/-- **Dissipation identity.**  Pairing the mass-action velocity with the gradient
`log (c_i / c*_i)` of the Lyapunov function gives minus the sum of pair contributions
`(R^+_r - R^-_r) log (R^+_r / R^-_r)`, using pair balance at `cs`. -/
theorem dissipation {cs c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hcs : ∀ i, 0 < cs i)
    (hbal : N.PairBalanced cs) :
    ∑ i, N.velocity c i * Real.log (c i / cs i)
      = - ∑ r, (N.forwardFlux c r - N.reverseFlux c r)
          * Real.log (N.forwardFlux c r / N.reverseFlux c r) := by
  have step1 : ∑ i, N.velocity c i * Real.log (c i / cs i)
      = ∑ r, (N.forwardFlux c r - N.reverseFlux c r)
          * ∑ i, (N.netStoichiometry r).coeff i * Real.log (c i / cs i) := by
    have h1 : ∀ i : Fin n, N.velocity c i * Real.log (c i / cs i)
        = Finset.sum (Finset.univ : Finset (Fin m))
            (fun (r : Fin m) =>
              ((N.forwardFlux c r - N.reverseFlux c r) * (N.netStoichiometry r).coeff i)
                * Real.log (c i / cs i)) := by
      intro i
      simp only [MassActionNetwork.velocity]
      rw [Finset.sum_mul]
    have hswap : Finset.sum (Finset.univ : Finset (Fin n))
          (fun (i : Fin n) => Finset.sum (Finset.univ : Finset (Fin m))
            (fun (r : Fin m) =>
              ((N.forwardFlux c r - N.reverseFlux c r) * (N.netStoichiometry r).coeff i)
                * Real.log (c i / cs i)))
        = Finset.sum (Finset.univ : Finset (Fin m))
          (fun (r : Fin m) => Finset.sum (Finset.univ : Finset (Fin n))
            (fun (i : Fin n) =>
              ((N.forwardFlux c r - N.reverseFlux c r) * (N.netStoichiometry r).coeff i)
                * Real.log (c i / cs i))) :=
      Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m)))
        (f := fun (i : Fin n) (r : Fin m) => ((N.forwardFlux c r - N.reverseFlux c r)
          * (N.netStoichiometry r).coeff i) * Real.log (c i / cs i))
    have hpull : Finset.sum (Finset.univ : Finset (Fin m))
          (fun (r : Fin m) => Finset.sum (Finset.univ : Finset (Fin n))
            (fun (i : Fin n) =>
              ((N.forwardFlux c r - N.reverseFlux c r) * (N.netStoichiometry r).coeff i)
                * Real.log (c i / cs i)))
        = Finset.sum (Finset.univ : Finset (Fin m))
            (fun (r : Fin m) => (N.forwardFlux c r - N.reverseFlux c r)
              * Finset.sum (Finset.univ : Finset (Fin n))
                (fun (i : Fin n) => (N.netStoichiometry r).coeff i * Real.log (c i / cs i))) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hfirst : ∑ i, N.velocity c i * Real.log (c i / cs i)
        = Finset.sum (Finset.univ : Finset (Fin n))
          (fun (i : Fin n) => Finset.sum (Finset.univ : Finset (Fin m))
            (fun (r : Fin m) =>
              ((N.forwardFlux c r - N.reverseFlux c r) * (N.netStoichiometry r).coeff i)
                * Real.log (c i / cs i))) := by
      apply Finset.sum_congr rfl
      intro i _
      exact h1 i
    rw [hfirst, hswap, hpull]
  rw [step1, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hbalr : N.forwardFlux cs r = N.reverseFlux cs r := hbal r
  have hzero : Real.log (N.forwardFlux cs r) - Real.log (N.reverseFlux cs r) = 0 := by
    rw [hbalr]
    ring
  rw [N.stoich_dot_log r hc hcs, hzero]
  have hlog : Real.log (N.forwardFlux c r) - Real.log (N.reverseFlux c r)
      = Real.log (N.forwardFlux c r / N.reverseFlux c r) := by
    rw [Real.log_div (ne_of_gt (N.forwardFlux_pos hc r)) (ne_of_gt (N.reverseFlux_pos hc r))]
  rw [hlog]
  ring

/-- Pointwise pair contribution: `(x - y) log (x / y) >= 0` for positive `x`, `y`. -/
theorem mul_log_div_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x - y) * Real.log (x / y) := by
  rcases le_total y x with h | h
  · have h1 : 0 ≤ x - y := by linarith
    have h2 : 0 ≤ Real.log (x / y) := by
      apply Real.log_nonneg
      rw [one_le_div hy]
      exact h
    exact mul_nonneg h1 h2
  · have h1 : x - y ≤ 0 := by linarith
    have h2 : Real.log (x / y) ≤ 0 := by
      apply Real.log_nonpos (le_of_lt (div_pos hx hy))
      rw [div_le_one hy]
      exact h
    exact mul_nonneg_of_nonpos_of_nonpos h1 h2

/-- Pointwise pair contribution vanishes exactly when the pair is balanced. -/
theorem mul_log_div_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x - y) * Real.log (x / y) = 0 ↔ x = y := by
  constructor
  · intro h
    rcases lt_trichotomy x y with hlt | heq | hgt
    · have h1 : x - y < 0 := by linarith
      have h2 : Real.log (x / y) < 0 := by
        apply Real.log_neg (div_pos hx hy)
        rw [div_lt_one hy]
        exact hlt
      have hpos : 0 < (x - y) * Real.log (x / y) := mul_pos_of_neg_of_neg h1 h2
      linarith
    · exact heq
    · have h1 : 0 < x - y := by linarith
      have h2 : 0 < Real.log (x / y) := by
        apply Real.log_pos
        rw [one_lt_div hy]
        exact hgt
      have hpos : 0 < (x - y) * Real.log (x / y) := mul_pos h1 h2
      linarith
  · intro h
    rw [h]
    simp

/-- **Nonpositivity.**  Along the flow of a pair-balanced network the Lyapunov function does
not increase: its derivative `sum_i c_dot_i log (c_i / c*_i)` is nonpositive. -/
theorem dissipation_nonpos {cs c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hcs : ∀ i, 0 < cs i)
    (hbal : N.PairBalanced cs) :
    ∑ i, N.velocity c i * Real.log (c i / cs i) ≤ 0 := by
  rw [N.dissipation hc hcs hbal]
  have hnn : 0 ≤ ∑ r, (N.forwardFlux c r - N.reverseFlux c r)
      * Real.log (N.forwardFlux c r / N.reverseFlux c r) := by
    refine Finset.sum_nonneg fun r _ => ?_
    exact mul_log_div_nonneg (N.forwardFlux_pos hc r) (N.reverseFlux_pos hc r)
  linarith

/-- **Stationarity characterisation.**  The dissipation vanishes if and only if every
reaction pair is balanced at `c`, i.e. `c` is a stationary point of the mass-action flow. -/
theorem dissipation_eq_zero_iff {cs c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (hcs : ∀ i, 0 < cs i)
    (hbal : N.PairBalanced cs) :
    (∑ i, N.velocity c i * Real.log (c i / cs i) = 0) ↔ N.velocity c = 0 := by
  have hident := N.dissipation hc hcs hbal
  have hnn : ∀ r ∈ (Finset.univ : Finset (Fin m)),
      0 ≤ (N.forwardFlux c r - N.reverseFlux c r) * Real.log (N.forwardFlux c r / N.reverseFlux c r) :=
    fun r _ => mul_log_div_nonneg (N.forwardFlux_pos hc r) (N.reverseFlux_pos hc r)
  constructor
  · intro h
    rw [hident] at h
    have hsum : ∑ r, (N.forwardFlux c r - N.reverseFlux c r)
        * Real.log (N.forwardFlux c r / N.reverseFlux c r) = 0 := by linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
    funext i
    simp only [MassActionNetwork.velocity]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hFR : N.forwardFlux c r = N.reverseFlux c r :=
      (mul_log_div_eq_zero_iff (N.forwardFlux_pos hc r) (N.reverseFlux_pos hc r)).mp
        (hz r (Finset.mem_univ r))
    rw [hFR]
    ring
  · intro h
    rw [h]
    simp

end MassActionNetwork

end CBLYAP

/-! ## ---- end source module Proofs.lean ---- -/

/-! ## ---- begin source module Statements.lean ---- -/

/-
  Card-level statements for TH-000130 (CBLYAP): complex-balanced equilibria and the
  logarithmic Lyapunov function of a mass-action network.

  Every declaration in `namespace CBLYAP.Card` restates one engine lemma of `Proofs`
  with all arguments explicit, so that downstream relation analysis sees the full
  hypotheses (positivity of the trajectory and of the reference equilibrium, and
  the pair-balance hypothesis on the reference state).
-/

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

/-! ## ---- end source module Statements.lean ---- -/

