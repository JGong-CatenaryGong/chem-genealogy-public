/-
  ChemLean — Imaginary-Time Ground-State Projection (TH-000084), concrete checks of the evolution
  equation.

  虚时基态投影：演化方程的具体检查.

  `ChemLean.ITSP.Hamiltonian` carries a total linear operator on the state space, so a concrete
  Hamiltonian needs a bounded energy ladder.  This file works on the sequence space
  `ℓ²(ℕ; ℂ)` of `Proofs/Examples.lean` with two bounded ladders:

  * `ladderB`, `SB` — the bounded strictly increasing ladder `E_n = n / (n + 1)`
    (`E_0 = 0`, `E_1 = 1 / 2`);
  * `ladderE`, `SE` — a bounded twofold-degenerate ladder (`E_0 = E_1 = 0`).

  * `diagOp`, `diagHamiltonianOf` — the diagonal operator `(Ĥ x)_n = E_n x_n` as a
    `ChemLean.ITSP.Hamiltonian` (`diagHamiltonian` for `SB`, `diagHamiltonianE` for `SE`);
  * `SB_op_e_zero`, `SB_op_e_one` — the eigen equation `Ĥ ψ_n = E_n ψ_n` evaluated;
  * `SB_op_state_one`, `SB_hasDerivAt_one`, `SB_deriv_one_ne_zero` — the derivative of the evolved
    state at `τ = 1` computed by the evolution equation is the nonzero vector
    `-(1 / 2) e^{-1 / 2} ψ_1`: the equation has genuine content (the state is not stationary);
  * `SB_hasDerivAt_one_of_diagonal` — the unpacked form of the evolution equation instantiated;
  * `SB_projection`, `SB_approaches_witness` — the primary theorem and its phase-free form
    instantiated on `SB`, with `ψ_0 = e_0` as explicit witness;
  * `SE_approaches_witness` — a witness for the phase-free form of the degenerate theorem on a
    degenerate bounded ladder.

  Theory Card: TH-000084 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Examples

open Filter Topology
open scoped Classical ENNReal

namespace ChemLean.ITSP

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

namespace Examples

/-- Coordinates of a convergent eigenfunction expansion of a system whose eigenfunctions are the
standard unit vectors. -/
theorem coord_tsum_system (S : SpectralSystem L2) (hS : ∀ n, S.eigenfunction n = e n)
    {a : ℕ → ℂ} (ha : Summable fun n => a n • S.eigenfunction n) (m : ℕ) :
    (∑' n, a n • S.eigenfunction n) m = a m := by
  rw [show (∑' n, a n • S.eigenfunction n) = ∑' n, a n • e n from
    tsum_congr fun n => by rw [hS n]]
  exact coord_tsum (ha.congr fun n => by rw [hS n]) m

/-- Coordinates of the standard unit vectors: `e_m n = δ_{n m}`. -/
@[simp] theorem e_apply (m n : ℕ) : e m n = if n = m then 1 else 0 := by
  simp [e, lp.single_apply, Pi.single_apply]

/-! ### The diagonal operator of a bounded ladder -/

/-- Pointwise bound behind the boundedness of the diagonal operator. -/
theorem abs_mul_sq_le (a b : ℝ) (h : |a| ≤ 1) : (|a| * b) ^ 2 ≤ b ^ 2 := by
  have h2 : |a| ^ 2 ≤ 1 := by
    have h1 := (sq_le_sq₀ (abs_nonneg a) (abs_nonneg (1 : ℝ))).mpr h
    simpa using h1
  calc (|a| * b) ^ 2 = |a| ^ 2 * b ^ 2 := mul_pow _ _ 2
    _ ≤ 1 * b ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg b)
    _ = b ^ 2 := by ring

/-- The diagonal operator `(Ĥ x)_n = E_n x_n` of a ladder `E` with `|E_n| ≤ 1` on `ℓ²`. -/
def diagOp (E : ℕ → ℝ) (hE : ∀ n, |E n| ≤ 1) : L2 →ₗ[ℂ] L2 where
  toFun x :=
    ⟨fun n => E n * x n, by
      have hx : Summable fun i => ‖x i‖ ^ 2 := by
        simpa using (lp.memℓp x).summable (p := 2) (by simp)
      refine memℓp_gen ?_
      have key : Summable fun i => ‖E i * x i‖ ^ 2 := by
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ hx
        intro n
        have hn : ‖E n * x n‖ ^ 2 = (|E n| * ‖x n‖) ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖E n * x n‖ ^ 2 = (|E n| * ‖x n‖) ^ 2 := hn
          _ ≤ ‖x n‖ ^ 2 := abs_mul_sq_le _ _ (hE n)
      simpa using key⟩
  map_add' x y := by
    ext n
    show E n * (x n + y n) = E n * x n + E n * y n
    ring
  map_smul' r x := by
    ext n
    show E n * (r * x n) = r * (E n * x n)
    ring

/-- Coordinates of the diagonal operator. -/
theorem diagOp_apply (E : ℕ → ℝ) (hE : ∀ n, |E n| ≤ 1) (x : L2) (n : ℕ) :
    diagOp E hE x n = E n * x n := rfl

/-- The diagonal operator acts term by term on convergent eigenfunction expansions. -/
theorem diagOp_diag_system (S : SpectralSystem L2) (hS : ∀ n, S.eigenfunction n = e n)
    (hE : ∀ n, |S.energy n| ≤ 1) {a : ℕ → ℂ}
    (ha : Summable fun n => a n • S.eigenfunction n)
    (hEa : Summable fun n => (S.energy n * a n) • S.eigenfunction n) :
    diagOp S.energy hE (∑' n, a n • S.eigenfunction n) =
      ∑' n, (S.energy n * a n) • S.eigenfunction n := by
  refine lp.ext (funext fun m => ?_)
  rw [diagOp_apply, coord_tsum_system S hS ha m, coord_tsum_system S hS hEa m]

/-- The diagonal Hamiltonian of a system on `ℓ²` whose ladder is bounded by `1`. -/
def diagHamiltonianOf (S : SpectralSystem L2) (hS : ∀ n, S.eigenfunction n = e n)
    (hE : ∀ n, |S.energy n| ≤ 1) : Hamiltonian S where
  op := diagOp S.energy hE
  diag := fun _ ha hEa => diagOp_diag_system S hS hE ha hEa

/-- Coordinates of the diagonal Hamiltonian. -/
theorem diagHamiltonianOf_apply (S : SpectralSystem L2) (hS : ∀ n, S.eigenfunction n = e n)
    (hE : ∀ n, |S.energy n| ≤ 1) (x : L2) (n : ℕ) :
    (diagHamiltonianOf S hS hE).op x n = S.energy n * x n := rfl

/-! ### A bounded strictly increasing ladder -/

/-- The bounded strictly increasing ladder `E_n = n / (n + 1)`: `E_0 = 0`, `E_1 = 1 / 2`,
`E_n → 1`. -/
def ladderB : ℕ → ℝ := fun n => (n : ℝ) / ((n : ℝ) + 1)

theorem ladderB_zero : ladderB 0 = 0 := by norm_num [ladderB]

theorem ladderB_one : ladderB 1 = 1 / 2 := by norm_num [ladderB]

theorem ladderB_nonneg (n : ℕ) : 0 ≤ ladderB n := div_nonneg (Nat.cast_nonneg n) (by positivity)

theorem ladderB_le_one (n : ℕ) : ladderB n ≤ 1 := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact (div_le_one h1).mpr (by linarith)

theorem ladderB_abs_le_one (n : ℕ) : |ladderB n| ≤ 1 :=
  abs_le.2 ⟨by linarith [ladderB_nonneg n], ladderB_le_one n⟩

theorem monotone_ladderB : Monotone ladderB := by
  intro a b hab
  have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have h : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  show (a : ℝ) / ((a : ℝ) + 1) ≤ (b : ℝ) / ((b : ℝ) + 1)
  refine (div_le_div_iff₀ ha hb).mpr ?_
  nlinarith

/-- The bounded ladder `E_n = n / (n + 1)` on `ℓ²`. -/
def SB : SpectralSystem L2 := ofLadder ladderB monotone_ladderB

@[simp] theorem SB_eigenfunction (n : ℕ) : SB.eigenfunction n = e n := rfl

@[simp] theorem SB_energy_zero : SB.energy 0 = 0 := ladderB_zero

@[simp] theorem SB_energy_one : SB.energy 1 = 1 / 2 := ladderB_one

theorem SB_gap : SB.energy 0 < SB.energy 1 := by simp

/-- The diagonal Hamiltonian of the bounded ladder `SB`. -/
def diagHamiltonian : Hamiltonian SB :=
  diagHamiltonianOf SB (fun _ => rfl) ladderB_abs_le_one

/-! ### The eigen equation on the bounded ladder -/

/-- `Ĥ ψ_0 = E_0 ψ_0` with `E_0 = 0`. -/
theorem SB_op_e_zero : diagHamiltonian.op (e 0) = SB.energy 0 • e 0 :=
  eigenfunction_eigen SB diagHamiltonian 0

/-- `Ĥ ψ_1 = E_1 ψ_1` with `E_1 = 1 / 2`. -/
theorem SB_op_e_one : diagHamiltonian.op (e 1) = SB.energy 1 • e 1 :=
  eigenfunction_eigen SB diagHamiltonian 1

/-- The evolved state of the trial state `(1, 1, 0, …)` at `τ = 1` (`V_ref = 0`) has coordinates
`c_n e^{-E_n}`. -/
theorem SB_state_one_coord (m : ℕ) :
    (imaginaryTimeState SB c11 0 1) m = c11 m * Complex.exp (-(SB.energy m : ℝ)) := by
  have h : (imaginaryTimeState SB c11 0 1) m = imaginaryTimeAmplitude SB c11 0 1 m :=
    coord_tsum_system SB (fun _ => rfl)
      (SB.summable_imaginaryTimeState (V := 0) (τ := 1) normalizable_c11 zero_le_one) m
  rw [h]
  simp [imaginaryTimeAmplitude]

/-- `Ĥ` acting on the evolved state at `τ = 1`: only the first excited level contributes, with
`E_1 c_1 e^{-E_1} = (1 / 2) e^{-1 / 2}`. -/
theorem SB_op_state_one :
    diagHamiltonian.op (imaginaryTimeState SB c11 0 1) =
      ((1 / 2 : ℝ) * Complex.exp (-(1 / 2 : ℝ))) • e 1 := by
  refine lp.ext (funext fun m => ?_)
  have h1 : (diagHamiltonian.op (imaginaryTimeState SB c11 0 1)) m =
      SB.energy m * (imaginaryTimeState SB c11 0 1) m :=
    diagHamiltonianOf_apply SB (fun _ => rfl) ladderB_abs_le_one _ m
  have h2 : SB.energy m * (imaginaryTimeState SB c11 0 1) m =
      SB.energy m * (c11 m * Complex.exp (-(SB.energy m : ℝ))) :=
    congrArg _ (SB_state_one_coord m)
  refine Eq.trans (h1.trans h2) ?_
  rcases m with _ | m | m
  · simp
  · simp
  · simp [c11, Nat.not_lt.mpr (by omega : 2 ≤ m + 2)]

/-! ### The evolution equation on the bounded ladder -/

/-- The evolution equation at `τ = 1` on the bounded ladder: the evolved state
`Ψ(τ) = ∑_n c_n e^{-E_n τ} ψ_n` of the trial state `(1, 1, 0, …)` is differentiable with
derivative `-(1 / 2) e^{-1 / 2} ψ_1`. -/
theorem SB_hasDerivAt_one :
    HasDerivAt (imaginaryTimeState SB c11 0)
      (-(((1 / 2 : ℝ) * Complex.exp (-(1 / 2 : ℝ))) • e 1)) 1 := by
  have h := imaginaryTimeState_solves_evolution (S := SB) diagHamiltonian (c := c11) 0
    normalizable_c11 (τ := 1) one_pos
  have hd : -(diagHamiltonian.op (imaginaryTimeState SB c11 0 1) -
      (0 : ℝ) • imaginaryTimeState SB c11 0 1) =
      -(((1 / 2 : ℝ) * Complex.exp (-(1 / 2 : ℝ))) • e 1) := by
    rw [zero_smul, sub_zero, SB_op_state_one]
  exact h.congr_deriv hd

/-- The derivative is nonzero: the evolved state is not stationary, so the evolution equation is
not the trivial identity `0 = 0`. -/
theorem SB_deriv_one_ne_zero : deriv (imaginaryTimeState SB c11 0) 1 ≠ 0 := by
  intro h
  rw [SB_hasDerivAt_one.deriv] at h
  have hk : (1 / 2 : ℝ) * Complex.exp (-(1 / 2 : ℝ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  rcases smul_eq_zero.mp (neg_eq_zero.mp h) with h0 | h0
  · exact hk h0
  · exact e_ne_zero 1 h0

/-- The unpacked form of the evolution equation instantiated: the operator is the diagonal
operator and its side condition is the term-by-term action on eigenfunction expansions. -/
theorem SB_hasDerivAt_one_of_diagonal :
    HasDerivAt (imaginaryTimeState SB c11 0)
      (-(diagOp SB.energy ladderB_abs_le_one (imaginaryTimeState SB c11 0 1) -
        (0 : ℝ) • imaginaryTimeState SB c11 0 1)) 1 :=
  imaginaryTimeState_solves_evolution_of_diagonal SB (diagOp SB.energy ladderB_abs_le_one)
    (fun _ ha hEa => diagOp_diag_system SB (fun _ => rfl) ladderB_abs_le_one ha hEa) 0
    normalizable_c11 one_pos

/-! ### The projection theorem on the bounded ladder -/

/-- The primary theorem on the bounded ladder: the trial state `(1, 1, 0, …)` projects onto the
ground state `ψ_0 = e_0`. -/
theorem SB_projection (V : ℝ) :
    Tendsto (fun τ => normalizedState SB c11 V τ) atTop (𝓝 (e 0)) := by
  have h := ground_state_projection_limit (S := SB) V normalizable_c11 (by simp [c11_zero])
    monotone_ladderB SB_gap
  have hlim : (c11 0 / (‖c11 0‖ : ℂ)) • SB.eigenfunction 0 = e 0 := by simp
  rw [hlim] at h
  exact h

/-- Explicit witness for the phase-free form of the primary theorem: `ψ_0 = e_0` is a unit ground
eigenfunction and the limit of the normalized state. -/
theorem SB_approaches_witness (V : ℝ) :
    ‖e 0‖ = 1 ∧ diagHamiltonian.op (e 0) = SB.energy 0 • e 0 ∧
      Tendsto (fun τ => normalizedState SB c11 V τ) atTop (𝓝 (e 0)) :=
  ⟨norm_e 0, SB_op_e_zero, SB_projection V⟩

/-! ### A bounded twofold-degenerate ladder -/

/-- A bounded twofold-degenerate ladder: `E_0 = E_1 = 0`, `E_n = n / (n + 1)` for `n ≥ 2`. -/
def ladderE : ℕ → ℝ := fun n => if n < 2 then 0 else (n : ℝ) / ((n : ℝ) + 1)

theorem monotone_ladderE : Monotone ladderE := by
  intro a b hab
  dsimp [ladderE]
  split_ifs with ha hb
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg b) (by positivity)
  · exfalso; omega
  · exact monotone_ladderB hab

theorem ladderE_abs_le_one (n : ℕ) : |ladderE n| ≤ 1 := by
  dsimp [ladderE]
  split_ifs with h
  · simp
  · exact ladderB_abs_le_one n

/-- The bounded twofold-degenerate ladder on `ℓ²`. -/
def SE : SpectralSystem L2 := ofLadder ladderE monotone_ladderE

@[simp] theorem SE_eigenfunction (n : ℕ) : SE.eigenfunction n = e n := rfl

theorem ladderE_zero : ladderE 0 = 0 := by simp [ladderE]

theorem ladderE_one : ladderE 1 = 0 := by simp [ladderE]

@[simp] theorem SE_energy_zero : SE.energy 0 = 0 := ladderE_zero

@[simp] theorem SE_energy_one : SE.energy 1 = 0 := ladderE_one

/-- The diagonal Hamiltonian of the bounded degenerate ladder `SE`. -/
def diagHamiltonianE : Hamiltonian SE :=
  diagHamiltonianOf SE (fun _ => rfl) ladderE_abs_le_one

/-- The ground levels of the bounded degenerate ladder are exactly `0` and `1`. -/
theorem SE_isGroundLevel (n : ℕ) : SE.isGroundLevel n ↔ n < 2 := by
  simp only [ChemLean.Kernel.SpectralModel.isGroundLevel, SE, ofLadder, ladderE]
  by_cases h : n < 2
  · simp [h]
  · have h2 : 2 ≤ n := by omega
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_two.trans_le h2
    have hne : (n : ℝ) / ((n : ℝ) + 1) ≠ 0 := by positivity
    simp [h, hne]

theorem SE_degenerate : ∃ n, n ≠ 0 ∧ SE.isGroundLevel n :=
  ⟨1, by omega, (SE_isGroundLevel 1).2 (by omega)⟩

/-- The ground component of the trial state `(0, 1, 1, 0, …)` is the degenerate ground
eigenfunction `ψ_1`. -/
theorem SE_groundComponent_c011 : groundComponent SE c011 = e 1 := by
  rw [groundComponent]
  simp only [SE_eigenfunction]
  rw [tsum_smul_e_eq_sum (s := {1, 2}) ?_]
  · simp [SE_isGroundLevel, c011]
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    push Not at hn
    simp [c011, hn.1, hn.2]

/-- The degenerate ground eigenfunction `ψ_1` is annihilated by the diagonal Hamiltonian:
`Ĥ ψ_1 = E_0 ψ_1 = 0`. -/
theorem SE_op_e_one : diagHamiltonianE.op (e 1) = SE.energy 0 • e 1 := by
  have h := eigenfunction_eigen SE diagHamiltonianE 1
  rw [SE_energy_one] at h
  rw [SE_energy_zero]
  exact h

/-- Witness for the phase-free form of the degenerate theorem on a degenerate bounded ladder:
`ψ_1 = e_1` is a unit ground eigenfunction and the limit of the normalized state of the trial
state `(0, 1, 1, 0, …)`. -/
theorem SE_approaches_witness (V : ℝ) :
    ‖e 1‖ = 1 ∧ diagHamiltonianE.op (e 1) = SE.energy 0 • e 1 ∧
      Tendsto (fun τ => normalizedState SE c011 V τ) atTop (𝓝 (e 1)) := by
  refine ⟨norm_e 1, SE_op_e_one, ?_⟩
  have h := ground_component_projection_limit (S := SE) V normalizable_c011 monotone_ladderE
    (by rw [SE_groundComponent_c011]; exact e_ne_zero 1)
  rw [SE_groundComponent_c011] at h
  rw [← unitVector_e 1]
  exact h

end Examples

end

end ChemLean.ITSP
