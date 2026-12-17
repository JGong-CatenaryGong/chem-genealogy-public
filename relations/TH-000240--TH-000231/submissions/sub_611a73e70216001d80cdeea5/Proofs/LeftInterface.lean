import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Interface copy of TH-000240 (version 1) — left
Source theory: Two-Site Frenkel Exciton Bright and Dark State Selection / 二位点Frenkel激子的亮态与暗态选择
Accepted submission: `sub_d9eb3bd365363935ca307d12`; repo path: `theories/TH-000240/v1/submissions/sub_d9eb3bd365363935ca307d12`; repo commit: `2884cc4130dcb30822fb89846616e037cf84db46`.
This file copies the endpoint's accepted declarations verbatim (names, signatures, modifiers and proofs unchanged);
only module imports are regrouped so that the copy is self-contained and no endpoint declaration is altered.
-/

/-! ### Copied verbatim from `Definitions.lean` -/

/-
  Definitions for TH-000240 (FRENKEL2): Two-Site Frenkel Exciton
  Bright and Dark State Selection.

  Two localized site excitations with real onsite energy `E` and real
  intersite coupling `J` form the 2x2 Hamiltonian `H = [[E, J], [J, E]]`.
  The symmetric/antisymmetric eigenstates are `|±⟩ = (|1⟩ ± |2⟩)/√2` with
  energies `E ± J` and transition dipoles `μ_± = (μ_1 ± μ_2)/√2`.
-/

noncomputable section

open scoped BigOperators

namespace FRENKEL2

/-- Transition-dipole vector in three-dimensional space, represented by its
    three real Cartesian components. -/
abbrev Dipole : Type := Fin 3 → ℝ

/-- Two-site exciton amplitude vector: components on site 1 and site 2. -/
abbrev SiteState : Type := Fin 2 → ℝ

/-- Site-basis state `|1⟩`. -/
def site1 : SiteState := fun i => if i = 0 then 1 else 0

/-- Site-basis state `|2⟩`. -/
def site2 : SiteState := fun i => if i = 1 then 1 else 0

/-- Symmetric eigenstate `|+⟩ = (|1⟩ + |2⟩)/√2`. -/
def psiPlus : SiteState := fun i => (site1 i + site2 i) / Real.sqrt 2

/-- Antisymmetric eigenstate `|-⟩ = (|1⟩ - |2⟩)/√2`. -/
def psiMinus : SiteState := fun i => (site1 i - site2 i) / Real.sqrt 2

/-- The two-site Frenkel Hamiltonian matrix `H = [[E, J], [J, E]]`. -/
def hamiltonian (E J : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = j then E else J

/-- Action `H v` of the Hamiltonian matrix on a two-component amplitude vector. -/
def hamiltonianMul (E J : ℝ) (v : SiteState) : SiteState :=
  fun i => ∑ j : Fin 2, hamiltonian E J i j * v j

/-- Energy eigenvalue of the `+` eigenstate, `E_+ = E + J`. -/
def plusEnergy (E J : ℝ) : ℝ := E + J

/-- Energy eigenvalue of the `-` eigenstate, `E_- = E - J`. -/
def minusEnergy (E J : ℝ) : ℝ := E - J

/-- Eigenstate equations: `H |+⟩ = E_+ |+⟩` and `H |-⟩ = E_- |-⟩`. -/
def EigenstateEquations (E J : ℝ) : Prop :=
  hamiltonianMul E J psiPlus = plusEnergy E J • psiPlus ∧
  hamiltonianMul E J psiMinus = minusEnergy E J • psiMinus

/-- Dot product of two transition-dipole vectors. -/
def dipoleDot (a b : Dipole) : ℝ := ∑ i : Fin 3, a i * b i

/-- Squared norm `|μ|^2` of a transition-dipole vector. -/
def dipoleNormSq (a : Dipole) : ℝ := dipoleDot a a

/-- Transition dipole of a two-site superposition
    `v = c_1 |1⟩ + c_2 |2⟩`: `μ(v) = c_1 μ_1 + c_2 μ_2`. -/
def transitionDipole (mu1 mu2 : Dipole) (v : SiteState) : Dipole :=
  fun k => v 0 * mu1 k + v 1 * mu2 k

/-- Transition dipole of the `+` eigenstate, `μ_+ = (μ_1 + μ_2)/√2`. -/
def muPlus (mu1 mu2 : Dipole) : Dipole :=
  fun k => (mu1 k + mu2 k) / Real.sqrt 2

/-- Transition dipole of the `-` eigenstate, `μ_- = (μ_1 - μ_2)/√2`. -/
def muMinus (mu1 mu2 : Dipole) : Dipole :=
  fun k => (mu1 k - mu2 k) / Real.sqrt 2

/-- Radiative rate model: rate proportional to squared transition dipole,
    `k_rad = κ |μ|^2`, with proportionality constant `κ`. -/
def radiativeRate (kappa : ℝ) (mu : Dipole) : ℝ := kappa * dipoleNormSq mu

/-- Monomer reference radiative rate `κ |μ|^2`. -/
def monomerRate (kappa : ℝ) (mu : Dipole) : ℝ := kappa * dipoleNormSq mu

/-- Parallel-dipole (`μ_1 = μ_2 = μ`) selection rules:
    the `+` state is bright with `|μ_+|^2 = 2|μ|^2` and the `-` state is dark. -/
def ParallelSelection (mu : Dipole) : Prop :=
  dipoleNormSq (muPlus mu mu) = 2 * dipoleNormSq mu ∧
  dipoleNormSq (muMinus mu mu) = 0

/-- Antiparallel-dipole (`μ_1 = -μ_2 = μ`) selection rules:
    the `+` state is dark and the `-` state is bright with `|μ_-|^2 = 2|μ|^2`. -/
def AntiparallelSelection (mu : Dipole) : Prop :=
  dipoleNormSq (muPlus mu (-mu)) = 0 ∧
  dipoleNormSq (muMinus mu (-mu)) = 2 * dipoleNormSq mu

/-- Radiative-rate form of the parallel-dipole selection rules:
    the bright channel is twice the monomer rate and the dark channel vanishes. -/
def ParallelRadiativeSelection (kappa : ℝ) (mu : Dipole) : Prop :=
  radiativeRate kappa (muPlus mu mu) = 2 * monomerRate kappa mu ∧
  radiativeRate kappa (muMinus mu mu) = 0

/-- Radiative-rate form of the antiparallel-dipole selection rules:
    the `+` channel is dark and the `-` channel is twice the monomer rate. -/
def AntiparallelRadiativeSelection (kappa : ℝ) (mu : Dipole) : Prop :=
  radiativeRate kappa (muPlus mu (-mu)) = 0 ∧
  radiativeRate kappa (muMinus mu (-mu)) = 2 * monomerRate kappa mu

/-- Bundled two-site Frenkel selection statement: eigenstate equations,
    parallel/antiparallel dipole selection rules, and the corresponding
    radiative-rate laws. -/
def FrenkelSelectionStatement (E J kappa : ℝ) (mu : Dipole) : Prop :=
  EigenstateEquations E J ∧
  ParallelSelection mu ∧
  AntiparallelSelection mu ∧
  ParallelRadiativeSelection kappa mu ∧
  AntiparallelRadiativeSelection kappa mu

/-- Unit and reference-state convention for the two-site Frenkel model. -/
def frenkelConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "E, J, E_±, μ_1, μ_2, μ_±"
  unit := "coherent energy unit for E, J, E_±; coherent dipole unit for μ vectors with |μ|^2 = Σ_k μ_k^2"
  reference := "fixed-geometry pure two-site Frenkel model; zero of energy at onsite excitation E; no vibronic coupling, charge-transfer mixing, disorder or excimer relaxation"

end FRENKEL2

/-! ### Copied verbatim from `Proofs/Basic.lean` -/

/-
  Algebraic lemmas for TH-000240 (FRENKEL2).

  The proofs use only elementary real algebra: `(√2)^2 = 2`, the two-site
  matrix action, and the componentwise squared-norm sum over `Fin 3`.
-/

noncomputable section

open scoped BigOperators

namespace FRENKEL2

theorem sqrt2_sq : (Real.sqrt 2) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem sqrt2_pos : 0 < Real.sqrt 2 :=
  Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 2)

theorem inv_sqrt2_mul :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 : ℝ) / 2 := by
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Orthonormality of the two Frenkel eigenstates. -/
theorem psi_orthonormal :
    (∑ i : Fin 2, psiPlus i * psiPlus i) = 1 ∧
    (∑ i : Fin 2, psiMinus i * psiMinus i) = 1 ∧
    (∑ i : Fin 2, psiPlus i * psiMinus i) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [psiPlus, site1, site2, Fin.sum_univ_two]
    rw [inv_sqrt2_mul]
    norm_num
  · simp [psiMinus, site1, site2, Fin.sum_univ_two]
    ring_nf
    rw [sq, inv_sqrt2_mul]
    norm_num
  · simp [psiPlus, psiMinus, site1, site2, Fin.sum_univ_two]
    ring

/-- Eigenstate equations `H |±⟩ = E_± |±⟩` for `H = [[E, J], [J, E]]`. -/
theorem hamiltonian_eigenstates_proof (E J : ℝ) : EigenstateEquations E J := by
  unfold EigenstateEquations plusEnergy minusEnergy
  constructor
  · funext i
    fin_cases i <;>
      simp [hamiltonianMul, hamiltonian, psiPlus, site1, site2, Fin.sum_univ_two] <;>
      ring
  · funext i
    fin_cases i <;>
      simp [hamiltonianMul, hamiltonian, psiMinus, site1, site2, Fin.sum_univ_two] <;>
      ring

/-- The linear-combination transition dipole of `|+⟩` equals
    `(μ_1 + μ_2)/√2`. -/
theorem transitionDipole_psiPlus (mu1 mu2 : Dipole) :
    transitionDipole mu1 mu2 psiPlus = muPlus mu1 mu2 := by
  funext k
  unfold transitionDipole muPlus psiPlus site1 site2
  simp
  ring_nf

/-- The linear-combination transition dipole of `|-⟩` equals
    `(μ_1 - μ_2)/√2`. -/
theorem transitionDipole_psiMinus (mu1 mu2 : Dipole) :
    transitionDipole mu1 mu2 psiMinus = muMinus mu1 mu2 := by
  funext k
  unfold transitionDipole muMinus psiMinus site1 site2
  simp
  ring_nf

/-- Squared term for parallel dipoles:
    `((x + x)/√2)^2 = 2 x^2`. -/
theorem term_parallel (x : ℝ) :
    ((x + x) / Real.sqrt 2) * ((x + x) / Real.sqrt 2) = 2 * (x * x) := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := sqrt2_sq
  have hpos : 0 < Real.sqrt 2 := sqrt2_pos
  field_simp
  ring_nf
  rw [h2]
  ring

/-- Squared term for antiparallel dipoles:
    `((x - -x)/√2)^2 = 2 x^2`. -/
theorem term_antiparallel (x : ℝ) :
    ((x - -x) / Real.sqrt 2) * ((x - -x) / Real.sqrt 2) = 2 * (x * x) := by
  have h : x - -x = x + x := by ring
  rw [h]
  exact term_parallel x

theorem dipoleNormSq_muPlus_parallel (mu : Dipole) :
    dipoleNormSq (muPlus mu mu) = 2 * dipoleNormSq mu := by
  unfold dipoleNormSq dipoleDot muPlus
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact term_parallel (mu k)

theorem dipoleNormSq_muMinus_parallel (mu : Dipole) :
    dipoleNormSq (muMinus mu mu) = 0 := by
  unfold dipoleNormSq dipoleDot muMinus
  simp

theorem dipoleNormSq_muPlus_antiparallel (mu : Dipole) :
    dipoleNormSq (muPlus mu (-mu)) = 0 := by
  unfold dipoleNormSq dipoleDot muPlus
  simp

theorem dipoleNormSq_muMinus_antiparallel (mu : Dipole) :
    dipoleNormSq (muMinus mu (-mu)) = 2 * dipoleNormSq mu := by
  unfold dipoleNormSq dipoleDot muMinus
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact term_antiparallel (mu k)

/-- Parallel-dipole selection rules. -/
theorem parallel_selection_aux (mu : Dipole) : ParallelSelection mu :=
  ⟨dipoleNormSq_muPlus_parallel mu, dipoleNormSq_muMinus_parallel mu⟩

/-- Antiparallel-dipole selection rules. -/
theorem antiparallel_selection_aux (mu : Dipole) : AntiparallelSelection mu :=
  ⟨dipoleNormSq_muPlus_antiparallel mu, dipoleNormSq_muMinus_antiparallel mu⟩

/-- Parallel-dipole radiative-rate selection rules. -/
theorem parallel_radiative_aux (kappa : ℝ) (mu : Dipole) :
    ParallelRadiativeSelection kappa mu := by
  unfold ParallelRadiativeSelection
  constructor
  · unfold radiativeRate monomerRate
    rw [dipoleNormSq_muPlus_parallel mu]
    ring
  · unfold radiativeRate
    rw [dipoleNormSq_muMinus_parallel mu]
    ring

/-- Antiparallel-dipole radiative-rate selection rules. -/
theorem antiparallel_radiative_aux (kappa : ℝ) (mu : Dipole) :
    AntiparallelRadiativeSelection kappa mu := by
  unfold AntiparallelRadiativeSelection
  constructor
  · unfold radiativeRate
    rw [dipoleNormSq_muPlus_antiparallel mu]
    ring
  · unfold radiativeRate monomerRate
    rw [dipoleNormSq_muMinus_antiparallel mu]
    ring

/-- A genuinely bright channel is positive when the proportionality constant
    and the monomer squared dipole are positive. -/
theorem bright_channel_rate_pos (kappa : ℝ) (mu : Dipole)
    (hkappa : 0 < kappa) (hmu : 0 < dipoleNormSq mu) :
    0 < radiativeRate kappa (muPlus mu mu) := by
  unfold radiativeRate
  rw [dipoleNormSq_muPlus_parallel mu]
  exact mul_pos hkappa (mul_pos (by norm_num) hmu)

end FRENKEL2

/-! ### Copied verbatim from `Statements.lean` -/

/-
  Main statements for TH-000240 (FRENKEL2): Two-Site Frenkel Exciton
  Bright and Dark State Selection.

  All results are stated for real parameters `E`, `J`, `kappa` and a
  three-component transition-dipole vector `mu : Dipole`. No additional
  assumptions beyond the pure two-site Frenkel model are introduced.
-/

noncomputable section

open scoped BigOperators

namespace FRENKEL2

/-- Orthonormality of the eigenstates `|+⟩` and `|-⟩`. -/
theorem eigenstates_orthonormal :
    (∑ i : Fin 2, psiPlus i * psiPlus i) = 1 ∧
    (∑ i : Fin 2, psiMinus i * psiMinus i) = 1 ∧
    (∑ i : Fin 2, psiPlus i * psiMinus i) = 0 :=
  psi_orthonormal

/-- The eigenstate equations `H |+⟩ = (E + J)|+⟩` and
    `H |-⟩ = (E - J)|-⟩` for `H = [[E, J], [J, E]]`. -/
theorem eigenstate_equations (E J : ℝ) : EigenstateEquations E J :=
  hamiltonian_eigenstates_proof E J

/-- Transition dipole of `|+⟩` equals `(μ_1 + μ_2)/√2`. -/
theorem transitionDipole_plus_formula (mu1 mu2 : Dipole) :
    transitionDipole mu1 mu2 psiPlus = muPlus mu1 mu2 :=
  transitionDipole_psiPlus mu1 mu2

/-- Transition dipole of `|-⟩` equals `(μ_1 - μ_2)/√2`. -/
theorem transitionDipole_minus_formula (mu1 mu2 : Dipole) :
    transitionDipole mu1 mu2 psiMinus = muMinus mu1 mu2 :=
  transitionDipole_psiMinus mu1 mu2

/-- Energy splitting between the two eigenstates, `E_+ - E_- = 2J`. -/
theorem energy_splitting (E J : ℝ) :
    plusEnergy E J - minusEnergy E J = 2 * J := by
  unfold plusEnergy minusEnergy
  ring

/-- Parallel-dipole selection rules: `|μ_+|^2 = 2|μ|^2` and `|μ_-|^2 = 0`. -/
theorem parallel_selection_rules (mu : Dipole) : ParallelSelection mu :=
  parallel_selection_aux mu

/-- Antiparallel-dipole selection rules: the `+` channel is dark and
    `|μ_-|^2 = 2|μ|^2`. -/
theorem antiparallel_selection_rules (mu : Dipole) : AntiparallelSelection mu :=
  antiparallel_selection_aux mu

/-- Parallel-dipole radiative rates: bright channel twice monomer, dark zero. -/
theorem parallel_radiative_rates (kappa : ℝ) (mu : Dipole) :
    ParallelRadiativeSelection kappa mu :=
  parallel_radiative_aux kappa mu

/-- Antiparallel-dipole radiative rates: `+` channel dark, `-` channel twice
    the monomer rate. -/
theorem antiparallel_radiative_rates (kappa : ℝ) (mu : Dipole) :
    AntiparallelRadiativeSelection kappa mu :=
  antiparallel_radiative_aux kappa mu

/-- The selection rules reverse between parallel and antiparallel dipoles. -/
theorem selection_rules_reverse (mu : Dipole) :
    ParallelSelection mu ∧ AntiparallelSelection mu :=
  ⟨parallel_selection_rules mu, antiparallel_selection_rules mu⟩

/-- The bright radiative channel is strictly positive when the proportionality
    constant and the monomer squared dipole are positive. -/
theorem bright_channel_rate_positive (kappa : ℝ) (mu : Dipole)
    (hkappa : 0 < kappa) (hmu : 0 < dipoleNormSq mu) :
    0 < radiativeRate kappa (muPlus mu mu) :=
  bright_channel_rate_pos kappa mu hkappa hmu

/-- Parallel-dipole bright/dark selection packaged with the eigenstate
    energies. -/
theorem parallel_bright_dark_selection (E J : ℝ) (mu : Dipole) :
    EigenstateEquations E J ∧ ParallelSelection mu :=
  ⟨eigenstate_equations E J, parallel_selection_rules mu⟩

/-- Antiparallel-dipole bright/dark selection packaged with the eigenstate
    energies. -/
theorem antiparallel_bright_dark_selection (E J : ℝ) (mu : Dipole) :
    EigenstateEquations E J ∧ AntiparallelSelection mu :=
  ⟨eigenstate_equations E J, antiparallel_selection_rules mu⟩

/-- **Primary theorem.** Complete two-site Frenkel bright/dark selection
    statement: the eigenstates `|±⟩ = (|1⟩ ± |2⟩)/√2` obey
    `H |±⟩ = (E ± J)|±⟩`; for parallel dipoles the `+` state is bright with
    `|μ_+|^2 = 2|μ|^2` and the `-` state is dark; for antiparallel dipoles
    these rules reverse; and with `k_rad = κ|μ|^2` the bright channel has
    twice the monomer rate while the dark channel vanishes. -/
theorem bright_dark_selection (E J kappa : ℝ) (mu : Dipole) :
    FrenkelSelectionStatement E J kappa mu :=
  ⟨eigenstate_equations E J,
   parallel_selection_rules mu,
   antiparallel_selection_rules mu,
   parallel_radiative_rates kappa mu,
   antiparallel_radiative_rates kappa mu⟩

end FRENKEL2

/-! ### Copied verbatim from `Proofs/Witness.lean` -/

/-
  Concrete non-vacuity and non-triviality witnesses for TH-000240 (FRENKEL2).

  The dipole vector `witnessDipole = (1, 0, 0)` has squared norm `1`; taking
  `E = 2`, `J = 3`, `kappa = 3` gives explicit numerical values for the
  Hamiltonian eigenvalues, bright/dark squared dipoles, and radiative rates.
-/

noncomputable section

open scoped BigOperators

namespace FRENKEL2

/-- Concrete unit transition dipole along the first Cartesian axis. -/
def witnessDipole : Dipole := fun i => if i = 0 then 1 else 0

theorem witnessDipole_normSq : dipoleNormSq witnessDipole = 1 := by
  unfold dipoleNormSq dipoleDot witnessDipole
  simp

theorem witness_energy_values :
    plusEnergy 2 3 = 5 ∧ minusEnergy 2 3 = -1 := by
  unfold plusEnergy minusEnergy
  norm_num

theorem witness_eigenstate_equations : EigenstateEquations 2 3 :=
  eigenstate_equations 2 3

theorem witness_parallel_values :
    dipoleNormSq (muPlus witnessDipole witnessDipole) = 2 ∧
    dipoleNormSq (muMinus witnessDipole witnessDipole) = 0 := by
  have h := parallel_selection_rules witnessDipole
  simpa [ParallelSelection, witnessDipole_normSq] using h

theorem witness_antiparallel_values :
    dipoleNormSq (muPlus witnessDipole (-witnessDipole)) = 0 ∧
    dipoleNormSq (muMinus witnessDipole (-witnessDipole)) = 2 := by
  have h := antiparallel_selection_rules witnessDipole
  simpa [AntiparallelSelection, witnessDipole_normSq] using h

theorem witness_radiative_values :
    radiativeRate 3 (muPlus witnessDipole witnessDipole) = 6 ∧
    radiativeRate 3 (muMinus witnessDipole witnessDipole) = 0 ∧
    monomerRate 3 witnessDipole = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold radiativeRate
    rw [dipoleNormSq_muPlus_parallel, witnessDipole_normSq]
    norm_num
  · unfold radiativeRate
    rw [dipoleNormSq_muMinus_parallel]
    norm_num
  · unfold monomerRate
    rw [witnessDipole_normSq]
    norm_num

theorem witness_bright_dark_distinct :
    dipoleNormSq (muPlus witnessDipole witnessDipole) ≠
      dipoleNormSq (muMinus witnessDipole witnessDipole) := by
  rw [dipoleNormSq_muPlus_parallel, dipoleNormSq_muMinus_parallel, witnessDipole_normSq]
  norm_num

theorem witness_bright_positive :
    0 < radiativeRate 3 (muPlus witnessDipole witnessDipole) :=
  bright_channel_rate_positive 3 witnessDipole (by norm_num)
    (by rw [witnessDipole_normSq]; norm_num)

theorem witness_concrete_statement :
    FrenkelSelectionStatement 2 3 3 witnessDipole :=
  bright_dark_selection 2 3 3 witnessDipole

end FRENKEL2

