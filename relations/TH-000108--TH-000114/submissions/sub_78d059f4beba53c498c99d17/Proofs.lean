/-
  ChemRelation — proofs for the Legendre-potentials ↔ Gibbs-phase-rule
  composition.

  The module proves three layers:

  1. `deltaTransfer` and its sum lemmas: the elementary transfer moving one
     unit of one species from one phase to another is conserving
     (`deltaTransfer_conserved`), and its Gibbs weight is the chemical-potential
     difference across the two phases (`deltaTransfer_sum`).
  2. `conserved_stationary_iff_mu_eq`: a weighted sum over all conserving
     transfers vanishes if and only if the weights are independent of the
     phase.  This is the finite-sum core of chemical equilibrium.
  3. `totalG_hasDerivAt`: along a transfer process at fixed temperature and
     pressure, the derivative of the total Gibbs energy of the phase family is
     the chemical-potential weighted transfer.  It is obtained by summing the
     accepted left-hand identity `Legendre.Process.hasDerivAt_G` over phases.

  No `sorry`, no custom axiom, no umbrella `import Mathlib`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChemRelation

open scoped BigOperators

/-! ## Elementary component transfers -/

/-- The elementary transfer moving one unit of species `i` from phase `b` to
phase `a`: `+1` in phase `a`, `-1` in phase `b`, and `0` elsewhere. -/
noncomputable def deltaTransfer {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (a b : ι) (i : Fin m) : ι → Fin m → ℝ :=
  fun x j => if j = i then (if x = a then (1 : ℝ) else if x = b then -1 else 0) else 0

/-- A single-species, two-phase transfer is conserving. -/
lemma deltaTransfer_conserved {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {a b : ι} (hab : a ≠ b) (i : Fin m) :
    ConservedTransfer (deltaTransfer a b i) := by
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [deltaTransfer, ite_true]
    have hsplit : ∀ x : ι,
        (if x = a then (1 : ℝ) else if x = b then -1 else 0) =
          (if x = a then (1 : ℝ) else 0) + (if x = b then (-1 : ℝ) else 0) := by
      intro x
      by_cases hx : x = a
      · subst hx; simp [hab]
      · by_cases hx' : x = b
        · subst hx'; simp [hx]
        · simp [hx, hx']
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  · simp [deltaTransfer, hj]

/-- The Gibbs weight of the elementary transfer is the chemical-potential
difference between the two phases. -/
lemma deltaTransfer_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (μ : ι → Fin m → ℝ) {a b : ι} (hab : a ≠ b) (i : Fin m) :
    ∑ x, ∑ j, μ x j * deltaTransfer a b i x j = μ a i - μ b i := by
  have hinner : ∀ x : ι,
      ∑ j, μ x j * deltaTransfer a b i x j =
        μ x i * (if x = a then (1 : ℝ) else if x = b then -1 else 0) := by
    intro x
    simp only [deltaTransfer]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner]
  have hsplit : ∀ x : ι,
      μ x i * (if x = a then (1 : ℝ) else if x = b then -1 else 0) =
        μ x i * (if x = a then (1 : ℝ) else 0) +
          μ x i * (if x = b then (-1 : ℝ) else 0) := by
    intro x
    by_cases hx : x = a
    · subst hx; simp [hab]
    · by_cases hx' : x = b
      · subst hx'; simp [hx]
      · simp [hx, hx']
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']
  ring

/-- **Finite-sum core of chemical equilibrium.**  A weighted sum over every
component-conserving transfer vanishes precisely when the weights do not
depend on the phase.

The forward implication is witnessed by the elementary transfer
`deltaTransfer`, which isolates one species and one pair of phases; the reverse
implication uses conservation species by species. -/
theorem conserved_stationary_iff_mu_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℕ} (a0 : ι) (μ : ι → Fin m → ℝ) :
    (∀ ξ : ι → Fin m → ℝ, ConservedTransfer ξ →
        ∑ a, ∑ i, μ a i * ξ a i = 0) ↔
      (∀ a b i, μ a i = μ b i) := by
  constructor
  · intro h a b i
    by_cases hab : a = b
    · subst hab; rfl
    · have hzero := h (deltaTransfer a b i) (deltaTransfer_conserved hab i)
      have hval := deltaTransfer_sum μ hab i
      rw [hzero] at hval
      linarith
  · intro h ξ hξ
    have hspecies : ∀ i, ∑ a, μ a i * ξ a i = 0 := by
      intro i
      have hconst : ∀ a, μ a i = μ a0 i := fun a => h a a0 i
      simp_rw [hconst]
      rw [← Finset.mul_sum, hξ i, mul_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun i _ => hspecies i)

/-! ## Total Gibbs derivative along a conserving transfer -/

/-- **Total Gibbs derivative.**  For a phase family whose temperature and
pressure derivatives vanish at the bridge parameter (`T' = 0`, `p' = 0`) and
whose amount derivatives are the transfer `ξ`, the total Gibbs energy has
derivative $\sum_a\sum_i \mu_{a,i}\,\xi_{a,i}$.

The proof sums the accepted left-hand identity
`Legendre.Process.hasDerivAt_G` over the phase family, so at fixed `T` and `p`
the Gibbs differential reduces to its chemical-potential term. -/
theorem totalG_hasDerivAt {M : GibbsPhaseRule.NonReactingEquilibrium}
    {m : ℕ} {ι : Type*} [Fintype ι] (B : PhaseBridge M m ι)
    (ξ : ι → Fin m → ℝ)
    (hT : ∀ a, (B.phase a).T' B.t = 0)
    (hp : ∀ a, (B.phase a).p' B.t = 0)
    (hn : ∀ a i, (B.phase a).n' i B.t = ξ a i) :
    HasDerivAt B.totalG (∑ a, ∑ i, (B.phase a).μ i B.t * ξ a i) B.t := by
  have hsum : HasDerivAt (fun s => ∑ a, (B.phase a).G s)
      (∑ a, (-((B.phase a).S B.t) * (B.phase a).T' B.t
        + (B.phase a).V B.t * (B.phase a).p' B.t
        + ∑ i, (B.phase a).μ i B.t * (B.phase a).n' i B.t)) B.t := by
    have h := HasDerivAt.sum (u := Finset.univ)
      (fun a _ => (B.phase a).hasDerivAt_G B.t)
    convert h using 1
    ext s
    simp
  convert hsum using 1
  · rfl
  · simp [hT, hp, hn]

/-- Phase-independence of the weights is equivalent to equality with one
chosen reference phase.  Choosing a reference phase exhibits the equality
family as one condition per (non-reference phase, species), i.e. `C(P-1)`
nontrivial conditions. -/
theorem mu_eq_iff_base {ι : Type*} {m : ℕ} (a0 : ι) (μ : ι → Fin m → ℝ) :
    (∀ a b i, μ a i = μ b i) ↔ (∀ a i, μ a i = μ a0 i) := by
  constructor
  · intro h a i
    exact h a a0 i
  · intro h a b i
    rw [h a i, h b i]

/-- Chemical equilibrium in the bridge: the total Gibbs energy is stationary
under every component-conserving transfer if and only if every species has the
same chemical potential in all phases. -/
theorem chemical_stationary_iff {M : GibbsPhaseRule.NonReactingEquilibrium}
    {m : ℕ} {ι : Type*} [Fintype ι] (a0 : ι) (B : PhaseBridge M m ι) :
    ((∀ ξ : ι → Fin m → ℝ, ConservedTransfer ξ →
        ∑ a, ∑ i, (B.phase a).μ i B.t * ξ a i = 0) ↔
      (∀ a b i, (B.phase a).μ i B.t = (B.phase b).μ i B.t)) := by
  classical
  exact conserved_stationary_iff_mu_eq a0 (fun a i => (B.phase a).μ i B.t)

end ChemRelation
