import Definitions

/-!
# Statements for the hydrogenic-spectrum / spin-one-half relation

The main declaration `ChemRelation.Result` records a cross-theory premise
dependency: the left hydrogenic artifact treats `hbar` and the two-fold spin
multiplicity as inputs (a parameter with an explicit positivity hypothesis and
a hard-coded factor `2` in `HEN.degeneracyWithSpin`), while the right artifact
derives both `hbar C > 0` from the kernel Planck constant and exactly two
one-dimensional `S_z` eigenspaces.  Under the two symbol mappings of
`Definitions.lean`, the right artifact supplies those left inputs.

The module also contains compatibility-boundary lemmas: the two spin states are
distinct; the spin doublet is not an integer-`l` orbital shell; any spin
multiplicity reproducing the left spin-included degeneracy must equal `2`; and
the bridge premise fails when the `hbar` identification fails.  Finally,
`witness` gives a non-empty concrete instance.
-/

namespace ChemRelation

/-! ## The right spin count is exactly two -/

/-- The right spin-one-half representation has exactly two spin states: the two
`S_z` eigenspaces are each one-dimensional. -/
theorem spinStateCount_eq_two (C : ChemLean.Kernel.PhysicalConstants) :
    spinStateCount C = 2 := by
  unfold spinStateCount
  rw [SPINHALF.spinZ_eigenspace_up_finrank C,
    SPINHALF.spinZ_eigenspace_down_finrank C]

/-- The spin symbol mapping holds for every kernel `PhysicalConstants`. -/
theorem spinMapping_holds (C : ChemLean.Kernel.PhysicalConstants) :
    spinMapping C := by
  unfold spinMapping
  rw [spinStateCount_eq_two]

/-- The `hbar` symbol mapping holds at the right value. -/
theorem hbarMapping_self (C : ChemLean.Kernel.PhysicalConstants) :
    hbarMapping C (SPINHALF.hbar C) := rfl

/-- The combined bridge premise holds at `hbarL = SPINHALF.hbar C`. -/
theorem bridgePremise_holds (C : ChemLean.Kernel.PhysicalConstants) :
    bridgePremise C (SPINHALF.hbar C) :=
  ⟨hbarMapping_self C, spinMapping_holds C⟩

/-! ## Main result: cross-theory premise dependency -/

/-- **Main relation result.**

For every choice of kernel `PhysicalConstants` `C`, principal quantum number
`n > 0`, and positive left parameters (electron and nuclear masses, reduced
mass, charge, permittivity, Rydberg energy):

1. the right artifact proves `hbar C > 0`, which discharges the left's
   `hbar`-positivity hypothesis;
2. with the left `hbar` instantiated by `SPINHALF.hbar C`, the left Rydberg
   energy is positive (`HEN.rydberg_pos`);
3. the left orbital degeneracy is `n^2` (`HEN.degeneracy_eq`) and the right
   spin state count is `2` (`spinStateCount_eq_two`);
4. the left's spin-included degeneracy is `2 * n^2` and equals the product of
   the left orbital degeneracy with the right spin state count;
5. the bridge premise holds at `hbarL = SPINHALF.hbar C`;
6. the left level energies are negative and obey the `(n+1)^2 / n^2` ratio.

No operator, Hilbert space, Hamiltonian eigenvalue or radial wavefunction is
identified: the relation is confined to the degeneracy bookkeeping and to the
`hbar` hypothesis. -/
theorem Result (C : ChemLean.Kernel.PhysicalConstants) (n : ℕ) (hn : 0 < n)
    (me M mu Z ER e eps0 : ℝ) (hme : 0 < me) (hM : 0 < M) (hmu : 0 < mu)
    (he : 0 < e) (heps : 0 < eps0) (hZ : Z ≠ 0) (hER : 0 < ER) :
    (0 < SPINHALF.hbar C) ∧
    bridgePremise C (SPINHALF.hbar C) ∧
    (0 < HEN.rydbergEnergy me e eps0 (SPINHALF.hbar C)) ∧
    (HEN.degeneracy n = n ^ 2) ∧
    (spinStateCount C = 2) ∧
    (HEN.degeneracyWithSpin n = HEN.degeneracy n * spinStateCount C) ∧
    (HEN.degeneracyWithSpin n = 2 * n ^ 2) ∧
    (∀ k : ℕ, 0 < k → HEN.levelEnergy mu me Z ER k < 0) ∧
    (HEN.levelEnergy mu me Z ER n / HEN.levelEnergy mu me Z ER (n + 1) =
      ((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact SPINHALF.hbar_pos C
  · exact bridgePremise_holds C
  · exact HEN.rydberg_pos hme (ne_of_gt he) heps (ne_of_gt (SPINHALF.hbar_pos C))
  · exact HEN.degeneracy_eq n
  · exact spinStateCount_eq_two C
  · unfold HEN.degeneracyWithSpin
    rw [spinStateCount_eq_two]
    rw [Nat.mul_comm]
  · exact HEN.spin_degeneracy_eq n
  · intro k hk
    exact HEN.levelEnergy_neg hmu hme hZ hER hk
  · exact HEN.levelEnergy_ratio hn (ne_of_gt hmu) (ne_of_gt hme) hZ (ne_of_gt hER)

/-! ## Compatibility boundary / exclusion lemmas -/

/-- The two right `S_z` eigenvalues are distinct (in real terms), so the two
eigenspaces are genuinely different states; `hbar C > 0`. -/
theorem spin_eigenvalues_distinct (C : ChemLean.Kernel.PhysicalConstants) :
    SPINHALF.hbar C / 2 ≠ -(SPINHALF.hbar C / 2) := by
  have h := SPINHALF.hbar_pos C
  linarith

/-- The left spin-included factor is essential: any spin multiplicity `s`
reproducing `HEN.degeneracyWithSpin n = HEN.degeneracy n * s` at `n > 0` must
equal `2`.  Thus a hypothetical representation with a different spin count
would be distinguishable from the left's hard-coded factor. -/
theorem spin_multiplicity_two_necessary (n : ℕ) (hn : 0 < n) (s : ℕ)
    (hs : HEN.degeneracyWithSpin n = HEN.degeneracy n * s) : s = 2 := by
  have hdegpos : 0 < HEN.degeneracy n := by
    rw [HEN.degeneracy_eq n]
    exact pow_pos hn 2
  have h2 : 2 * HEN.degeneracy n = s * HEN.degeneracy n := by
    rw [Nat.mul_comm s (HEN.degeneracy n)]
    exact hs
  exact (Nat.eq_of_mul_eq_mul_right hdegpos h2).symm

/-- The right spin doublet (`2` states) is not an integer-`l` orbital shell
(`2l+1` states, always odd).  The two multiplicities are independent factors,
not two labels of the same orbital shell. -/
theorem spin_doublet_not_orbital_shell (C : ChemLean.Kernel.PhysicalConstants)
    (l : ℕ) : spinStateCount C ≠ orbitalShellMultiplicity l := by
  rw [spinStateCount_eq_two]
  unfold orbitalShellMultiplicity
  omega

/-- Failure of the `hbar` symbol mapping makes the bridge premise fail. -/
theorem bridgePremise_fails_of_hbar_ne (C : ChemLean.Kernel.PhysicalConstants)
    (hbarL : ℝ) (h : hbarL ≠ SPINHALF.hbar C) : ¬ bridgePremise C hbarL := by
  intro hb
  exact h hb.1

/-! ## Non-empty concrete witness -/

/-- Concrete witness: the kernel `SPINHALF.witnessConstants` (all constants `1`,
so `hbar = 1 / (2 * pi) > 0`) and `n = 2`, with left parameters
`me = M = e = eps0 = Z = ER = 1`, `mu = 1/2`.  The key arithmetic values are
`HEN.degeneracy 2 = 4`, `HEN.degeneracyWithSpin 2 = 8`, and
`spinStateCount = 2`. -/
theorem witness :
    (HEN.degeneracyWithSpin 2 =
        HEN.degeneracy 2 * spinStateCount SPINHALF.witnessConstants) ∧
    (spinStateCount SPINHALF.witnessConstants = 2) ∧
    (HEN.degeneracy 2 = 4) ∧
    (HEN.degeneracyWithSpin 2 = 8) ∧
    (0 < SPINHALF.hbar SPINHALF.witnessConstants) ∧
    (bridgePremise SPINHALF.witnessConstants
        (SPINHALF.hbar SPINHALF.witnessConstants)) := by
  have h := Result SPINHALF.witnessConstants 2 (by norm_num)
    1 1 (1 / 2) 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨h.2.2.2.2.2.1, h.2.2.2.2.1, ?_, ?_, h.1, h.2.1⟩
  · simpa using HEN.degeneracy_eq 2
  · simpa using HEN.spin_degeneracy_eq 2

end ChemRelation
