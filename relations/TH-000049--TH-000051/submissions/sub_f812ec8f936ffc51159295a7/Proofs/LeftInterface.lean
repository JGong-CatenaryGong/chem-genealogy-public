/-
  Left interface copy — TH-000049 Variational Theorem, version 3.
  submission_id: sub_b25d84f1db3acb2d6d059d42
  Declarations copied verbatim from Definitions.lean, Proofs/Analysis.lean, Statements.lean;
  package-local imports removed.
-/
import ChemLean.Kernel.Spectral
import Mathlib.Basic.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-
  TH-000049 — Variational Theorem.

  Definitions follow the Theory Card literally:
    E_φ = ⟨φ|Ĥ|φ⟩ = ∫ φ* Ĥ φ dτ,
    φ   = ∑_n c_n ψ_n   (expansion in the complete eigenfunction set of Ĥ),
    E_φ = ∑_n |c_n|² E_n,   ∑_n |c_n|² = 1  (normalised trial function),
    E_φ ≥ E_0,  with equality iff φ is the exact ground-state eigenfunction.

  The shared kernel interface `ChemLean.Kernel.VariationalInterface` (energy
  ladder bounded below by `E_0`, trial-state type, `energyExpectation`,
  `normalized`, `wellBehaved`) is reused, not redefined.  What the kernel does
  not carry is the eigenfunction expansion of the trial state; that is supplied
  here as an explicit structure `ExpansionModel` whose every field is an
  explicit premise (reported in `report.json.premise_gaps`).

  No measure theory, no operator theory, no boundary-condition analysis is
  hidden: the boundary conditions / admissibility of the trial function enter
  only through the kernel predicates `normalized` and `wellBehaved`, exactly as
  the card words them ("normalized, well-behaved trial function satisfying the
  boundary conditions of the problem").
-/

namespace VAR

open ChemLean.Kernel

/-- An **admissible** trial state: normalised and well-behaved (the card's
"normalized, well-behaved trial function satisfying the boundary conditions of
the problem").  This is only a conjunction of the two kernel predicates
`normalized` and `wellBehaved` of `ChemLean.Kernel.VariationalInterface`. -/
def Admissible {State : Type*} (V : VariationalInterface State) (φ : State) : Prop :=
  V.normalized φ ∧ V.wellBehaved φ

theorem admissible_iff {State : Type*} (V : VariationalInterface State) (φ : State) :
    Admissible V φ ↔ V.normalized φ ∧ V.wellBehaved φ :=
  Iff.rfl

/-- A variational model in which every admissible trial state is expanded in
the complete eigenfunction set of `Ĥ`.

Fields (all explicit premises, no hidden physics):
* `coeff φ n` — the expansion coefficient `c_n` of `φ` on the `n`-th exact
  eigenfunction `ψ_n`; the `n`-th exact energy is `energy n`.
* `norm_hasSum` — normalisation `∑_n |c_n|² = 1` for admissible `φ`.
* `expectation_eq` — the card's identity `E_φ = ∑_n |c_n|² E_n`.
* `expectation_summable` — the variational integral exists (convergence of the
  expansion of `⟨φ|Ĥ|φ⟩`).
* `IsEigenstate φ n` — `φ` is the exact `n`-th eigenfunction.
* `eigenstate_support` — an exact eigenfunction is supported on a single level.
* `eigenstate_of_ground_support` — a state supported on level `0` only is the
  exact ground-state eigenfunction (used only for the non-degenerate reading of
  the card's "if and only if"). -/
structure ExpansionModel (State : Type*) extends VariationalInterface State where
  coeff : State → ℕ → ℂ
  norm_hasSum : ∀ φ : State, normalized φ ∧ wellBehaved φ →
    HasSum (fun n => Complex.normSq (coeff φ n)) 1
  expectation_eq : ∀ φ : State, normalized φ ∧ wellBehaved φ →
    energyExpectation φ = ∑' n, Complex.normSq (coeff φ n) * energy n
  expectation_summable : ∀ φ : State, normalized φ ∧ wellBehaved φ →
    Summable (fun n => Complex.normSq (coeff φ n) * energy n)
  IsEigenstate : State → ℕ → Prop
  eigenstate_support : ∀ (φ : State) (n : ℕ), IsEigenstate φ n →
    ∀ m : ℕ, Complex.normSq (coeff φ m) ≠ 0 → m = n
  eigenstate_of_ground_support : ∀ φ : State,
    (∀ m : ℕ, Complex.normSq (coeff φ m) ≠ 0 → m = 0) → IsEigenstate φ 0

namespace ExpansionModel

/-- `φ` is an admissible trial state of `M` (normalised and well-behaved). -/
def Admissible {State : Type*} (M : ExpansionModel State) (φ : State) : Prop :=
  M.normalized φ ∧ M.wellBehaved φ

theorem admissible_iff {State : Type*} (M : ExpansionModel State) (φ : State) :
    M.Admissible φ ↔ M.normalized φ ∧ M.wellBehaved φ :=
  Iff.rfl

/-- The occupation weight `|c_n|²` of level `n` in the trial state `φ`. -/
noncomputable def weight {State : Type*} (M : ExpansionModel State) (φ : State) (n : ℕ) : ℝ :=
  Complex.normSq (M.coeff φ n)

theorem weight_nonneg {State : Type*} (M : ExpansionModel State) (φ : State) (n : ℕ) :
    0 ≤ M.weight φ n :=
  Complex.normSq_nonneg (M.coeff φ n)

/-- `φ` lies in the ground-state eigenspace: every level it occupies is
degenerate with the ground level (`E_n = E_0`). -/
def InGroundEigenspace {State : Type*} (M : ExpansionModel State) (φ : State) : Prop :=
  ∀ n : ℕ, M.weight φ n ≠ 0 → M.isGroundLevel n

/-- `φ` is an exact ground-state eigenfunction: it is the exact `n`-th
eigenfunction for some level degenerate with the ground level. -/
def IsGroundEigenstate {State : Type*} (M : ExpansionModel State) (φ : State) : Prop :=
  ∃ n : ℕ, M.IsEigenstate φ n ∧ M.isGroundLevel n

/-- The ground level is non-degenerate: every other level lies strictly above
`E_0`. -/
def NonDegenerateGround {State : Type*} (M : ExpansionModel State) : Prop :=
  ∀ n : ℕ, n ≠ 0 → M.energy 0 < M.energy n

end ExpansionModel

end VAR

/-
  TH-000049 — auxiliary analysis for the variational bound.

  The only analytic input is the nonnegative series
  `∑_n |c_n|² (E_n − E_0)`, whose sum is `E_φ − E_0`.  Everything here is
  derived from the explicit fields of `VAR.ExpansionModel`.
-/

namespace VAR

open ChemLean.Kernel

namespace ExpansionModel

/-- Every exact level lies at or above the ground level: `E_n − E_0 ≥ 0`. -/
theorem gap_nonneg {State : Type*} (M : ExpansionModel State) (n : ℕ) :
    0 ≤ M.energy n - M.energy 0 :=
  sub_nonneg.mpr (M.ground_le n)

/-- The weighted gap series `|c_n|² (E_n − E_0)` is summable for admissible `φ`. -/
theorem gap_summable {State : Type*} (M : ExpansionModel State) (φ : State)
    (hφ : M.Admissible φ) :
    Summable (fun n => M.weight φ n * (M.energy n - M.energy 0)) := by
  have h1 : Summable (fun n => M.weight φ n * M.energy n) :=
    M.expectation_summable φ hφ
  have h2 : Summable (fun n => M.weight φ n * M.energy 0) :=
    (M.norm_hasSum φ hφ).summable.mul_right (M.energy 0)
  have h3 : (fun n => M.weight φ n * (M.energy n - M.energy 0)) =
      fun n => M.weight φ n * M.energy n - M.weight φ n * M.energy 0 := by
    ext n; ring
  rw [h3]
  exact h1.sub h2

/-- Each term of the weighted gap series is nonnegative. -/
theorem gap_term_nonneg {State : Type*} (M : ExpansionModel State) (φ : State) (n : ℕ) :
    0 ≤ M.weight φ n * (M.energy n - M.energy 0) :=
  mul_nonneg (M.weight_nonneg φ n) (M.gap_nonneg n)

/-- The weighted gap series sums to `E_φ − E_0`. -/
theorem gap_tsum_eq {State : Type*} (M : ExpansionModel State) (φ : State)
    (hφ : M.Admissible φ) :
    (∑' n, M.weight φ n * (M.energy n - M.energy 0)) = M.energyExpectation φ - M.energy 0 := by
  have h1 : Summable (fun n => M.weight φ n * M.energy n) :=
    M.expectation_summable φ hφ
  have hn : HasSum (fun n => M.weight φ n) 1 := M.norm_hasSum φ hφ
  have h2 : Summable (fun n => M.weight φ n * M.energy 0) :=
    hn.summable.mul_right (M.energy 0)
  have h3 : (fun n => M.weight φ n * (M.energy n - M.energy 0)) =
      fun n => M.weight φ n * M.energy n - M.weight φ n * M.energy 0 := by
    ext n; ring
  have h4 : (fun n => M.weight φ n * M.energy 0) =
      fun n => M.energy 0 * M.weight φ n := by
    ext n; ring
  rw [h3, h1.tsum_sub h2, h4, hn.summable.tsum_mul_left (M.energy 0),
    hn.tsum_eq, M.expectation_eq φ hφ]
  simp only [weight]
  ring

end ExpansionModel

end VAR

/-
  TH-000049 — main results and concrete nontriviality witnesses.

  Primary declaration: `VAR.variational_upper_bound`.
-/

namespace VAR

open ChemLean.Kernel

/-! ### Main results -/

/-- **Main result.**  Variational theorem: for every admissible (normalised,
well-behaved) trial state `φ`, the variational integral is an upper bound for
the exact ground-state energy, `E_φ ≥ E_0`.

The proof is the card's own argument: expand `φ` in the eigenfunction set,
write `E_φ = ∑_n |c_n|² E_n`, and use `E_n ≥ E_0` for all `n` together with
`∑_n |c_n|² = 1`.  No operator theory or measure theory is used. -/
theorem variational_upper_bound {State : Type*} (M : ExpansionModel State) (φ : State)
    (hφ : M.Admissible φ) : M.energy 0 ≤ M.energyExpectation φ := by
  have hgap := M.gap_tsum_eq φ hφ
  have hnn : 0 ≤ ∑' n, M.weight φ n * (M.energy n - M.energy 0) :=
    tsum_nonneg (fun n => M.gap_term_nonneg φ n)
  linarith

/-- Equality characterisation.  `E_φ = E_0` holds exactly when `φ` occupies
only levels degenerate with the ground level, i.e. `φ` lies in the ground-state
eigenspace.  This is the form of the card's "equality iff `φ` is the exact
ground-state eigenfunction" that holds without a non-degeneracy assumption. -/
theorem variational_eq_iff_ground_eigenspace {State : Type*} (M : ExpansionModel State)
    (φ : State) (hφ : M.Admissible φ) :
    M.energyExpectation φ = M.energy 0 ↔ M.InGroundEigenspace φ := by
  have hgap := M.gap_tsum_eq φ hφ
  have hsum := M.gap_summable φ hφ
  have hnn : ∀ n, 0 ≤ M.weight φ n * (M.energy n - M.energy 0) :=
    fun n => M.gap_term_nonneg φ n
  constructor
  · intro h n hwn
    have hzero : (∑' m, M.weight φ m * (M.energy m - M.energy 0)) = 0 := by linarith
    have hle : M.weight φ n * (M.energy n - M.energy 0) ≤
        ∑' m, M.weight φ m * (M.energy m - M.energy 0) :=
      hsum.le_tsum n (fun m _ => hnn m)
    have hle0 : M.weight φ n * (M.energy n - M.energy 0) ≤ 0 := by linarith
    have hmul : M.weight φ n * (M.energy n - M.energy 0) = 0 :=
      le_antisymm hle0 (hnn n)
    rcases mul_eq_zero.mp hmul with hw | hd
    · exact absurd hw hwn
    · exact sub_eq_zero.mp hd
  · intro h
    have hall : ∀ n, M.weight φ n * (M.energy n - M.energy 0) = 0 := by
      intro n
      by_cases hw : M.weight φ n = 0
      · rw [hw, zero_mul]
      · have hg : M.energy n = M.energy 0 := h n hw
        rw [hg, sub_self, mul_zero]
    have hzero : (∑' n, M.weight φ n * (M.energy n - M.energy 0)) = 0 := by
      rw [tsum_congr hall, tsum_zero]
    linarith

/-- The sufficient direction of the card's equality clause, without any
non-degeneracy assumption: an exact ground-state eigenfunction attains `E_0`. -/
theorem ground_eigenstate_attains {State : Type*} (M : ExpansionModel State) (φ : State)
    (hφ : M.Admissible φ) (h : M.IsGroundEigenstate φ) :
    M.energyExpectation φ = M.energy 0 := by
  rw [variational_eq_iff_ground_eigenspace M φ hφ]
  rcases h with ⟨n, he, hg⟩
  intro m hwm
  have hm : m = n := M.eigenstate_support φ n he m hwm
  rw [hm]
  exact hg

/-- The card's "if and only if" in its literal form, under an explicit
non-degeneracy hypothesis on the ground level: for admissible `φ`,
`E_φ = E_0` iff `φ` is the exact ground-state eigenfunction. -/
theorem variational_eq_iff_ground_eigenstate_of_nondegenerate {State : Type*}
    (M : ExpansionModel State) (φ : State) (hφ : M.Admissible φ)
    (hnd : M.NonDegenerateGround) :
    M.energyExpectation φ = M.energy 0 ↔ M.IsGroundEigenstate φ := by
  constructor
  · intro h
    have hsup : M.InGroundEigenspace φ := (variational_eq_iff_ground_eigenspace M φ hφ).mp h
    have h0 : ∀ m, M.weight φ m ≠ 0 → m = 0 := by
      intro m hwm
      have hg : M.energy m = M.energy 0 := hsup m hwm
      by_contra hne
      have hlt : M.energy 0 < M.energy m := hnd m hne
      linarith
    exact ⟨0, M.eigenstate_of_ground_support φ h0, rfl⟩
  · intro h
    exact ground_eigenstate_attains M φ hφ h

/-! ### Concrete witness: a ladder `E_n = n + 1` on coefficient sequences

Trial states are complex coefficient sequences `φ : ℕ → ℂ`; `c_n = φ n`.  The
witness shows that the bound is attained (`groundState`), is strict in general
(`mixedState`), and that the normalisation hypothesis is load-bearing
(`unnormalizedState`). -/

/-- A concrete expansion model: exact energies `E_n = n + 1`, so `E_0 = 1` and
the ground level is non-degenerate. -/
noncomputable def ladderModel : ExpansionModel (ℕ → ℂ) where
  energy := fun n => (n : ℝ) + 1
  ground_le := fun n => by
    have h : ((0 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.zero_le n)
    linarith
  energyExpectation := fun φ => ∑' n, Complex.normSq (φ n) * ((n : ℝ) + 1)
  wellBehaved := fun φ => Summable (fun n => Complex.normSq (φ n) * ((n : ℝ) + 1))
  normalized := fun φ => HasSum (fun n => Complex.normSq (φ n)) 1
  coeff := fun φ n => φ n
  norm_hasSum := fun _ h => h.1
  expectation_eq := fun _ _ => rfl
  expectation_summable := fun _ h => h.2
  IsEigenstate := fun φ n => ∀ m, m ≠ n → φ m = 0
  eigenstate_support := fun φ n h m hm => by
    by_contra hne
    exact hm (by rw [h m hne]; simp)
  eigenstate_of_ground_support := fun φ h m hm => by
    by_contra hφ
    have hz : Complex.normSq (φ m) ≠ 0 := fun h0 => hφ (Complex.normSq_eq_zero.mp h0)
    exact absurd (h m hz) hm

/-- The exact ground-state eigenfunction of `ladderModel`: `c_0 = 1`, all other
coefficients zero. -/
noncomputable def groundState : ℕ → ℂ := fun n => if n = 0 then 1 else 0

/-- A normalised superposition `c_0 = 3/5`, `c_1 = 4/5`. -/
noncomputable def mixedState : ℕ → ℂ :=
  fun n => if n = 0 then ((3 / 5 : ℝ) : ℂ) else if n = 1 then ((4 / 5 : ℝ) : ℂ) else 0

/-- A well-behaved but **not** normalised state `c_0 = 1/2`. -/
noncomputable def unnormalizedState : ℕ → ℂ := fun n => if n = 0 then ((1 / 2 : ℝ) : ℂ) else 0

lemma groundState_weight : ∀ n, Complex.normSq (groundState n) = if n = 0 then (1 : ℝ) else 0 := by
  intro n
  by_cases h : n = 0
  · norm_num [groundState, h]
  · norm_num [groundState, h]

lemma groundState_gap : ∀ n,
    Complex.normSq (groundState n) * ((n : ℝ) + 1) = if n = 0 then (1 : ℝ) else 0 := by
  intro n
  by_cases h : n = 0
  · norm_num [groundState, h]
  · norm_num [groundState, h]

theorem groundState_normalized : HasSum (fun n => Complex.normSq (groundState n)) 1 := by
  have h := (hasSum_ite_eq 0 (1 : ℝ)).congr_fun (fun n => groundState_weight n)
  exact h

theorem groundState_wellBehaved :
    Summable (fun n => Complex.normSq (groundState n) * ((n : ℝ) + 1)) :=
  ((hasSum_ite_eq 0 (1 : ℝ)).congr_fun (fun n => groundState_gap n)).summable

theorem groundState_admissible : ladderModel.Admissible groundState :=
  ⟨groundState_normalized, groundState_wellBehaved⟩

theorem groundState_expectation : ladderModel.energyExpectation groundState = 1 := by
  show (∑' n, Complex.normSq (groundState n) * ((n : ℝ) + 1)) = 1
  exact ((hasSum_ite_eq 0 (1 : ℝ)).congr_fun (fun n => groundState_gap n)).tsum_eq

theorem ladderModel_energy_zero : ladderModel.energy 0 = 1 := by
  simp [ladderModel, Nat.cast_zero]

/-- Nontriviality: the bound is attained by the exact ground state. -/
theorem witness_groundState_attains :
    ladderModel.energyExpectation groundState = ladderModel.energy 0 := by
  rw [groundState_expectation, ladderModel_energy_zero]

/-- The ground state is an exact ground-state eigenfunction in the sense of
`IsGroundEigenstate`. -/
theorem witness_groundState_isGroundEigenstate : ladderModel.IsGroundEigenstate groundState := by
  refine ⟨0, ?_, rfl⟩
  intro m hm
  simp [groundState, hm]

lemma mixedState_weight : ∀ n, Complex.normSq (mixedState n) =
    (if n = 0 then (9 / 25 : ℝ) else 0) + (if n = 1 then (16 / 25 : ℝ) else 0) := by
  intro n
  by_cases h0 : n = 0
  · subst h0
    norm_num [mixedState, Complex.normSq_ofReal]
  · by_cases h1 : n = 1
    · subst h1
      norm_num [mixedState, h0, Complex.normSq_ofReal]
    · norm_num [mixedState, h0, h1]

lemma mixedState_gap : ∀ n, Complex.normSq (mixedState n) * ((n : ℝ) + 1) =
    (if n = 0 then (9 / 25 : ℝ) else 0) + (if n = 1 then (32 / 25 : ℝ) else 0) := by
  intro n
  by_cases h0 : n = 0
  · subst h0
    norm_num [mixedState, Complex.normSq_ofReal]
  · by_cases h1 : n = 1
    · subst h1
      norm_num [mixedState, h0, Complex.normSq_ofReal]
    · norm_num [mixedState, h0, h1]

theorem mixedState_normalized : HasSum (fun n => Complex.normSq (mixedState n)) 1 := by
  have h := ((hasSum_ite_eq 0 (9 / 25 : ℝ)).add (hasSum_ite_eq 1 (16 / 25 : ℝ))).congr_fun
    (fun n => mixedState_weight n)
  have h1 : (9 / 25 : ℝ) + 16 / 25 = 1 := by norm_num
  rwa [h1] at h

theorem mixedState_wellBehaved :
    Summable (fun n => Complex.normSq (mixedState n) * ((n : ℝ) + 1)) :=
  (((hasSum_ite_eq 0 (9 / 25 : ℝ)).add (hasSum_ite_eq 1 (32 / 25 : ℝ))).congr_fun
    (fun n => mixedState_gap n)).summable

theorem mixedState_admissible : ladderModel.Admissible mixedState :=
  ⟨mixedState_normalized, mixedState_wellBehaved⟩

theorem mixedState_expectation : ladderModel.energyExpectation mixedState = 41 / 25 := by
  show (∑' n, Complex.normSq (mixedState n) * ((n : ℝ) + 1)) = 41 / 25
  have h := (((hasSum_ite_eq 0 (9 / 25 : ℝ)).add (hasSum_ite_eq 1 (32 / 25 : ℝ))).congr_fun
    (fun n => mixedState_gap n)).tsum_eq
  have h1 : (9 / 25 : ℝ) + 32 / 25 = 41 / 25 := by norm_num
  rwa [h1] at h

/-- Nontriviality: the bound is strict for a normalised superposition, so the
main theorem is not an identity. -/
theorem witness_mixedState_strict :
    ladderModel.energy 0 < ladderModel.energyExpectation mixedState := by
  rw [ladderModel_energy_zero, mixedState_expectation]
  norm_num

/-- The main theorem instantiated on the concrete normalised superposition. -/
theorem witness_mixedState_upper_bound :
    ladderModel.energy 0 ≤ ladderModel.energyExpectation mixedState :=
  variational_upper_bound ladderModel mixedState mixedState_admissible

lemma unnormalizedState_weight : ∀ n, Complex.normSq (unnormalizedState n) =
    if n = 0 then (1 / 4 : ℝ) else 0 := by
  intro n
  by_cases h : n = 0
  · subst h
    norm_num [unnormalizedState, Complex.normSq_ofReal]
  · norm_num [unnormalizedState, h]

lemma unnormalizedState_gap : ∀ n, Complex.normSq (unnormalizedState n) * ((n : ℝ) + 1) =
    if n = 0 then (1 / 4 : ℝ) else 0 := by
  intro n
  by_cases h : n = 0
  · subst h
    norm_num [unnormalizedState, Complex.normSq_ofReal]
  · norm_num [unnormalizedState, h]

theorem unnormalizedState_wellBehaved :
    Summable (fun n => Complex.normSq (unnormalizedState n) * ((n : ℝ) + 1)) :=
  ((hasSum_ite_eq 0 (1 / 4 : ℝ)).congr_fun (fun n => unnormalizedState_gap n)).summable

theorem unnormalizedState_not_normalized :
    ¬ HasSum (fun n => Complex.normSq (unnormalizedState n)) 1 := by
  intro h
  have h2 : HasSum (fun n => Complex.normSq (unnormalizedState n)) (1 / 4 : ℝ) :=
    (hasSum_ite_eq 0 (1 / 4 : ℝ)).congr_fun (fun n => unnormalizedState_weight n)
  have h3 : (1 / 4 : ℝ) = 1 := h2.unique h
  norm_num at h3

theorem unnormalizedState_expectation :
    ladderModel.energyExpectation unnormalizedState = 1 / 4 := by
  show (∑' n, Complex.normSq (unnormalizedState n) * ((n : ℝ) + 1)) = 1 / 4
  exact ((hasSum_ite_eq 0 (1 / 4 : ℝ)).congr_fun
    (fun n => unnormalizedState_gap n)).tsum_eq

/-- Nontriviality: the normalisation hypothesis is load-bearing.  A
well-behaved but unnormalised state violates the bound `E_φ ≥ E_0`. -/
theorem witness_normalization_load_bearing :
    ladderModel.wellBehaved unnormalizedState ∧
      ¬ ladderModel.normalized unnormalizedState ∧
      ladderModel.energyExpectation unnormalizedState < ladderModel.energy 0 := by
  refine ⟨unnormalizedState_wellBehaved, unnormalizedState_not_normalized, ?_⟩
  rw [unnormalizedState_expectation, ladderModel_energy_zero]
  norm_num

theorem ladderModel_nonDegenerate : ladderModel.NonDegenerateGround := by
  intro n hn
  simp only [ladderModel, Nat.cast_zero]
  have h : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  linarith

/-- The full "if and only if" of the card, instantiated on the concrete
non-degenerate ladder. -/
theorem witness_eq_iff_ground_eigenstate (φ : ℕ → ℂ) (hφ : ladderModel.Admissible φ) :
    ladderModel.energyExpectation φ = ladderModel.energy 0 ↔
      ladderModel.IsGroundEigenstate φ :=
  variational_eq_iff_ground_eigenstate_of_nondegenerate ladderModel φ hφ
    ladderModel_nonDegenerate

end VAR
