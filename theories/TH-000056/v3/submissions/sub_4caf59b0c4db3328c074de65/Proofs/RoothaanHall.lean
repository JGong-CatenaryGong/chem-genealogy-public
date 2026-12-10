/-
Roothaan–Hall self-consistent-field equations: proofs.

All matrix-level assertions of the theory card for the closed-shell finite-basis
(LCAO) Hartree–Fock equations: the elementwise/matrix form equivalence, idempotence
of the density matrix, symmetry of the Fock matrix, orbital energies as Rayleigh
quotients, the energy decomposition and the exact second-order expansion of the SCF
energy. A one-function model at the end certifies that the assumptions are inhabited.
-/
import Statements
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace ChemLean.Theory.RoothaanHall

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Elementary sum and matrix lemmas -/

theorem sum_swap_pair (f : ι → ι → ℝ) :
    (∑ l, ∑ s, f l s) = ∑ l, ∑ s, f s l := by
  rw [Finset.sum_comm]

/-- A constant times a double sum is the double sum of the scaled entries. -/
theorem mul_double_sum (a : ℝ) (f : ι → ι → ℝ) :
    a * (∑ μ, ∑ ν, f μ ν) = ∑ μ, ∑ ν, a * f μ ν := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Finset.mul_sum]

/-! ### Matrix form of the Roothaan–Hall equations -/

theorem roothaanHall_iff_matrix (S F : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (ε : κ → ℝ) :
    RoothaanHallEquations S F C ε ↔ RoothaanHallMatrix S F C ε := by
  have key : ∀ μ i, (S * C * diagonal ε) μ i = (∑ ν, S μ ν * C ν i) * ε i := by
    intro μ i
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
  constructor
  · intro h
    change F * C = S * C * diagonal ε
    ext μ i
    rw [Matrix.mul_apply, key μ i]
    exact (h μ i).trans (mul_comm _ _)
  · intro h μ i
    change F * C = S * C * diagonal ε at h
    have h' := congrFun (congrFun h μ) i
    rw [Matrix.mul_apply, key μ i] at h'
    rw [h', mul_comm]

/-- The Roothaan–Hall equations in matrix form `FC = SCE`. -/
theorem roothaanHall_matrixForm (S F : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (ε : κ → ℝ) :
    MatrixFormStatement S F C ε :=
  (roothaanHall_iff_matrix S F C ε).mp

/-! ### Density matrix: symmetry and idempotence -/

theorem densityMatrix_transpose (C : Matrix ι κ ℝ) :
    (densityMatrix C)ᵀ = densityMatrix C := by
  rw [densityMatrix, transpose_smul, transpose_mul, transpose_transpose]

theorem densityMatrix_symm (C : Matrix ι κ ℝ) :
    ∀ μ ν, densityMatrix C μ ν = densityMatrix C ν μ := by
  intro μ ν
  have h := congrFun (congrFun (densityMatrix_transpose C) ν) μ
  simpa [Matrix.transpose_apply] using h

/-- `P S P = 2 P` for the closed-shell density built from `S`-orthonormal orbitals. -/
theorem densityMatrix_idempotent (S : Matrix ι ι ℝ) (C : Matrix ι κ ℝ)
    (horth : SOrthonormal S C) :
    DensityIdempotenceStatement S C := by
  have horth' : Cᵀ * S * C = (1 : Matrix κ κ ℝ) := horth
  change ((2 : ℝ) • (C * Cᵀ)) * S * ((2 : ℝ) • (C * Cᵀ)) = (2 : ℝ) • ((2 : ℝ) • (C * Cᵀ))
  have step1 : ((2 : ℝ) • (C * Cᵀ)) * S * ((2 : ℝ) • (C * Cᵀ))
      = (4 : ℝ) • ((C * Cᵀ) * S * (C * Cᵀ)) := by
    rw [smul_mul, Matrix.mul_smul, smul_mul, smul_smul]
    norm_num
  have step2 : (C * Cᵀ) * S * (C * Cᵀ) = C * Cᵀ := by
    calc (C * Cᵀ) * S * (C * Cᵀ) = C * (Cᵀ * S * C) * Cᵀ := by simp only [Matrix.mul_assoc]
      _ = C * (1 : Matrix κ κ ℝ) * Cᵀ := by rw [horth']
      _ = C * Cᵀ := by simp
  have step3 : (4 : ℝ) • (C * Cᵀ) = (2 : ℝ) • ((2 : ℝ) • (C * Cᵀ)) := by
    rw [smul_smul]
    norm_num
  rw [step1, step2, step3]

/-! ### Linearity of the two-electron contraction -/

theorem coulombExchange_decomp (eri : ERI ι) (P : Matrix ι ι ℝ) :
    coulombExchange eri P = coulombPart eri P - (1 / 2 : ℝ) • exchangePart eri P := by
  ext μ ν
  have h : ∀ l s, P l s * (eri μ ν l s - (1 / 2) * eri μ l ν s)
      = P l s * eri μ ν l s - (1 / 2) * (P l s * eri μ l ν s) := fun l s => by ring
  simp only [coulombExchange, coulombPart, exchangePart, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, h, Finset.sum_sub_distrib, Finset.mul_sum]

theorem coulombPart_add (eri : ERI ι) (P Q : Matrix ι ι ℝ) :
    coulombPart eri (P + Q) = coulombPart eri P + coulombPart eri Q := by
  ext μ ν
  simp only [coulombPart, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem exchangePart_add (eri : ERI ι) (P Q : Matrix ι ι ℝ) :
    exchangePart eri (P + Q) = exchangePart eri P + exchangePart eri Q := by
  ext μ ν
  simp only [exchangePart, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem coulombPart_smul (eri : ERI ι) (c : ℝ) (P : Matrix ι ι ℝ) :
    coulombPart eri (c • P) = c • coulombPart eri P := by
  ext μ ν
  simp only [coulombPart, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem exchangePart_smul (eri : ERI ι) (c : ℝ) (P : Matrix ι ι ℝ) :
    exchangePart eri (c • P) = c • exchangePart eri P := by
  ext μ ν
  simp only [exchangePart, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `G` is additive in the density: the Fock matrix depends affinely on `P`. -/
theorem coulombExchange_add (eri : ERI ι) (P Q : Matrix ι ι ℝ) :
    coulombExchange eri (P + Q) = coulombExchange eri P + coulombExchange eri Q := by
  rw [coulombExchange_decomp, coulombExchange_decomp, coulombExchange_decomp,
    coulombPart_add, exchangePart_add, smul_add]
  abel

theorem coulombExchange_smul (eri : ERI ι) (c : ℝ) (P : Matrix ι ι ℝ) :
    coulombExchange eri (c • P) = c • coulombExchange eri P := by
  ext μ ν
  simp only [coulombExchange, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-! ### Symmetry of the Fock matrix -/

theorem coulombPart_symm (eri : ERI ι)
    (h1 : ∀ a b c d, eri a b c d = eri b a c d) (P : Matrix ι ι ℝ) :
    ∀ μ ν, coulombPart eri P μ ν = coulombPart eri P ν μ := by
  intro μ ν
  simp only [coulombPart]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro s _
  rw [h1 μ ν l s]

theorem exchangePart_symm (eri : ERI ι)
    (h2 : ∀ a b c d, eri a b c d = eri a b d c)
    (h3 : ∀ a b c d, eri a b c d = eri c d a b)
    (P : Matrix ι ι ℝ) (hP : ∀ a b, P a b = P b a) :
    ∀ μ ν, exchangePart eri P μ ν = exchangePart eri P ν μ := by
  intro μ ν
  simp only [exchangePart]
  calc ∑ l, ∑ s, P l s * eri μ l ν s
      = ∑ l, ∑ s, P s l * eri μ s ν l := sum_swap_pair (fun l s => P l s * eri μ l ν s)
    _ = ∑ l, ∑ s, P l s * eri ν l μ s := by
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro s _
          rw [hP s l, h3 μ s ν l]

theorem coulombExchange_symm (eri : ERI ι)
    (h1 : ∀ a b c d, eri a b c d = eri b a c d)
    (h2 : ∀ a b c d, eri a b c d = eri a b d c)
    (h3 : ∀ a b c d, eri a b c d = eri c d a b)
    (P : Matrix ι ι ℝ) (hP : ∀ a b, P a b = P b a) :
    ∀ μ ν, coulombExchange eri P μ ν = coulombExchange eri P ν μ := by
  intro μ ν
  simp only [coulombExchange_decomp]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [coulombPart_symm eri h1 P μ ν, exchangePart_symm eri h2 h3 P hP μ ν]

/-- A symmetric core Hamiltonian and eight-fold symmetric two-electron integrals give a
symmetric Fock matrix. -/
theorem fockMatrix_symmetric (H : Matrix ι ι ℝ) (eri : ERI ι)
    (hH : ∀ a b, H a b = H b a)
    (h1 : ∀ a b c d, eri a b c d = eri b a c d)
    (h2 : ∀ a b c d, eri a b c d = eri a b d c)
    (h3 : ∀ a b c d, eri a b c d = eri c d a b)
    (P : Matrix ι ι ℝ) (hP : ∀ a b, P a b = P b a) :
    FockSymmetryStatement H eri P := by
  intro μ ν
  change H μ ν + coulombExchange eri P μ ν = H ν μ + coulombExchange eri P ν μ
  rw [hH μ ν, coulombExchange_symm eri h1 h2 h3 P hP μ ν]

/-! ### The Frobenius pairing -/

theorem traceProduct_add_left (A B C : Matrix ι ι ℝ) :
    traceProduct (A + B) C = traceProduct A C + traceProduct B C := by
  simp only [traceProduct, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem traceProduct_add_right (A B C : Matrix ι ι ℝ) :
    traceProduct A (B + C) = traceProduct A B + traceProduct A C := by
  simp only [traceProduct, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem traceProduct_sub_right (A B C : Matrix ι ι ℝ) :
    traceProduct A (B - C) = traceProduct A B - traceProduct A C := by
  simp only [traceProduct, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem traceProduct_smul_right (c : ℝ) (A B : Matrix ι ι ℝ) :
    traceProduct A (c • B) = c * traceProduct A B := by
  simp only [traceProduct, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  ring

theorem traceProduct_comm (A B : Matrix ι ι ℝ) :
    traceProduct A B = traceProduct B A := by
  simp only [traceProduct]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  exact mul_comm _ _

/-! ### Self-adjointness of the four-index contraction -/

/-- Swap the two index pairs of a four-fold sum. -/
theorem sum4_comm (f : ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d
      = ∑ p : ι × ι, ∑ q : ι × ι, f p.1 p.2 q.1 q.2 := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ q : ι × ι, ∑ p : ι × ι, f p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
          simp only [Fintype.sum_prod_type]

/-- The bilinear contraction `⟨P, K(Q)⟩` of a four-index kernel. -/
noncomputable def contraction (K : ι → ι → ι → ι → ℝ) (P Q : Matrix ι ι ℝ) : ℝ :=
  ∑ μ, ∑ ν, P μ ν * (∑ l, ∑ s, Q l s * K μ ν l s)

theorem contraction_swap (K : ι → ι → ι → ι → ℝ)
    (hK : ∀ a b c d, K a b c d = K c d a b) (P Q : Matrix ι ι ℝ) :
    contraction K P Q = contraction K Q P := by
  simp only [contraction]
  calc ∑ μ, ∑ ν, P μ ν * (∑ l, ∑ s, Q l s * K μ ν l s)
      = ∑ μ, ∑ ν, ∑ l, ∑ s, P μ ν * Q l s * K μ ν l s := by
          simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ μ, ∑ ν, ∑ l, ∑ s, P μ ν * Q l s * K l s μ ν := by
          apply Finset.sum_congr rfl
          intro μ _
          apply Finset.sum_congr rfl
          intro ν _
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro s _
          rw [hK μ ν l s]
    _ = ∑ l, ∑ s, ∑ μ, ∑ ν, P μ ν * Q l s * K l s μ ν := by
          rw [sum4_comm]
    _ = ∑ l, ∑ s, ∑ μ, ∑ ν, Q l s * P μ ν * K l s μ ν := by
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro μ _
          apply Finset.sum_congr rfl
          intro ν _
          ring
    _ = ∑ μ, ∑ ν, ∑ l, ∑ s, Q μ ν * P l s * K μ ν l s := by
          rw [← sum4_comm]
    _ = ∑ μ, ∑ ν, Q μ ν * (∑ l, ∑ s, P l s * K μ ν l s) := by
          simp only [Finset.mul_sum, mul_assoc]

theorem traceProduct_coulombPart_comm (eri : ERI ι)
    (h3 : ∀ a b c d, eri a b c d = eri c d a b) (P Q : Matrix ι ι ℝ) :
    traceProduct P (coulombPart eri Q) = traceProduct Q (coulombPart eri P) := by
  simpa only [traceProduct, coulombPart, contraction] using
    (contraction_swap (fun a b c d => eri a b c d) h3 P Q)

theorem traceProduct_exchangePart_comm (eri : ERI ι)
    (h1 : ∀ a b c d, eri a b c d = eri b a c d)
    (h2 : ∀ a b c d, eri a b c d = eri a b d c)
    (P Q : Matrix ι ι ℝ) :
    traceProduct P (exchangePart eri Q) = traceProduct Q (exchangePart eri P) := by
  have hK : ∀ a b c d, eri a c b d = eri c a d b := by
    intro a b c d
    rw [h1 a c b d, h2 c a b d]
  simpa only [traceProduct, exchangePart, contraction] using
    (contraction_swap (fun a b c d => eri a c b d) hK P Q)

/-- `G` is self-adjoint for the Frobenius pairing: `⟨P, G(Q)⟩ = ⟨Q, G(P)⟩`. -/
theorem coulombExchange_selfAdjoint (eri : ERI ι)
    (h1 : ∀ a b c d, eri a b c d = eri b a c d)
    (h2 : ∀ a b c d, eri a b c d = eri a b d c)
    (h3 : ∀ a b c d, eri a b c d = eri c d a b)
    (P Q : Matrix ι ι ℝ) :
    traceProduct P (coulombExchange eri Q) = traceProduct Q (coulombExchange eri P) := by
  simp only [coulombExchange_decomp]
  rw [traceProduct_sub_right, traceProduct_sub_right, traceProduct_smul_right,
    traceProduct_smul_right, traceProduct_coulombPart_comm eri h3,
    traceProduct_exchangePart_comm eri h1 h2]

/-! ### Energy functional -/

theorem fockMatrix_add_density (H : Matrix ι ι ℝ) (eri : ERI ι) (P Q : Matrix ι ι ℝ) :
    fockMatrix H eri (P + Q) = fockMatrix H eri P + coulombExchange eri Q := by
  simp only [fockMatrix, coulombExchange_add]
  abel

/-- The SCF energy decomposes as `E = ⟨P, H⟩ + 1/2 ⟨P, G(P)⟩`. -/
theorem closedShellEnergy_decomposition (H : Matrix ι ι ℝ) (eri : ERI ι)
    (P : Matrix ι ι ℝ) :
    EnergyDecompositionStatement H eri P := by
  change closedShellEnergy P H (fockMatrix H eri P)
    = traceProduct P H + (1 / 2) * traceProduct P (coulombExchange eri P)
  simp only [closedShellEnergy, fockMatrix, traceProduct_add_right]
  ring

/-- Exact second-order expansion of the SCF energy: the Fock matrix is its gradient. -/
theorem closedShellEnergy_taylor (H : Matrix ι ι ℝ) (eri : ERI ι)
    (h1 : ∀ a b c d, eri a b c d = eri b a c d)
    (h2 : ∀ a b c d, eri a b c d = eri a b d c)
    (h3 : ∀ a b c d, eri a b c d = eri c d a b)
    (P Q : Matrix ι ι ℝ) :
    SecondOrderStatement H eri P Q := by
  change closedShellEnergy (P + Q) H (fockMatrix H eri (P + Q))
      = closedShellEnergy P H (fockMatrix H eri P) + traceProduct Q (fockMatrix H eri P)
        + (1 / 2) * traceProduct Q (coulombExchange eri Q)
  simp only [closedShellEnergy, fockMatrix, coulombExchange_add, traceProduct_add_left,
    traceProduct_add_right]
  rw [coulombExchange_selfAdjoint eri h1 h2 h3 P Q]
  ring

/-! ### Orbital energies -/

theorem orbitalEnergy_rayleigh (S F : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (ε : κ → ℝ)
    (hRH : RoothaanHallEquations S F C ε)
    (horth : ∀ i, ∑ μ, ∑ ν, C μ i * S μ ν * C ν i = 1) :
    OrbitalEnergyStatement S F C ε := by
  intro _ _ i
  have h1 : ∑ μ, C μ i * (∑ ν, F μ ν * C ν i)
      = ∑ μ, ∑ ν, C μ i * F μ ν * C ν i := by
    simp only [Finset.mul_sum, mul_assoc]
  have h2 : ∑ μ, C μ i * (ε i * ∑ ν, S μ ν * C ν i)
      = ε i * ∑ μ, ∑ ν, C μ i * S μ ν * C ν i := by
    have hL : ∑ μ, C μ i * (ε i * ∑ ν, S μ ν * C ν i)
        = ∑ μ, ∑ ν, C μ i * (ε i * (S μ ν * C ν i)) := by
      apply Finset.sum_congr rfl
      intro μ _
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hL, mul_double_sum]
    apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro ν _
    ring
  calc ε i = ε i * 1 := by ring
    _ = ε i * (∑ μ, ∑ ν, C μ i * S μ ν * C ν i) := by rw [horth i]
    _ = ∑ μ, C μ i * (ε i * ∑ ν, S μ ν * C ν i) := h2.symm
    _ = ∑ μ, C μ i * (∑ ν, F μ ν * C ν i) := by
          apply Finset.sum_congr rfl
          intro μ _
          rw [hRH μ i]
    _ = ∑ μ, ∑ ν, C μ i * F μ ν * C ν i := h1

/-! ### Self-consistency and the packaged theorem -/

theorem isSelfConsistent_iff (H : Matrix ι ι ℝ) (eri : ERI ι) (S : Matrix ι ι ℝ)
    (C : Matrix ι κ ℝ) (ε : κ → ℝ) :
    IsSelfConsistent H eri S C ε ↔
      (RoothaanHallMatrix S (fockMatrix H eri (densityMatrix C)) C ε ∧ SOrthonormal S C) := by
  rw [IsSelfConsistent, roothaanHall_iff_matrix]

/-- Diagonal entries of the `S`-Gram matrix of the occupied block, written as the
physically familiar double sum `∑_μ ∑_ν C_{μi} S_{μν} C_{νi}`. -/
theorem sOrthonormal_entry (S : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (i : κ) :
    (Cᵀ * S * C) i i = ∑ μ, ∑ ν, C μ i * S μ ν * C ν i := by
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [sum_swap_pair (fun a b => (C b i * S b a) * C a i)]

theorem sOrthonormal_diag (S : Matrix ι ι ℝ) (C : Matrix ι κ ℝ)
    (h : SOrthonormal S C) (i : κ) :
    ∑ μ, ∑ ν, C μ i * S μ ν * C ν i = 1 := by
  have h' : (Cᵀ * S * C) i i = (1 : Matrix κ κ ℝ) i i := by
    rw [show Cᵀ * S * C = (1 : Matrix κ κ ℝ) from h]
  rw [Matrix.one_apply_eq] at h'
  rw [sOrthonormal_entry] at h'
  exact h'

/-- **The Roothaan–Hall theorem.** A self-consistent closed-shell LCAO solution satisfies
the matrix equations `FC = SCE`, has an idempotent density and a symmetric Fock matrix,
its eigenvalues are the Rayleigh quotients (orbital energies) of the Fock matrix, the
energy decomposes as `E = ⟨P,H⟩ + ½⟨P,G(P)⟩`, and the SCF energy admits the exact
second-order expansion with gradient `F(P)`. -/
theorem roothaanHall_scf_theorem (H : Matrix ι ι ℝ) (eri : ERI ι) (S : Matrix ι ι ℝ)
    (C : Matrix ι κ ℝ) (ε : κ → ℝ)
    (horth : SOrthonormal S C)
    (hRH : RoothaanHallEquations S (fockMatrix H eri (densityMatrix C)) C ε)
    (hH : ∀ a b, H a b = H b a)
    (h1 : ∀ a b c d, eri a b c d = eri b a c d)
    (h2 : ∀ a b c d, eri a b c d = eri a b d c)
    (h3 : ∀ a b c d, eri a b c d = eri c d a b) :
    RoothaanHallStatement H eri S C ε := by
  have hcol : ∀ i, ∑ μ, ∑ ν, C μ i * S μ ν * C ν i = 1 :=
    fun i => sOrthonormal_diag S C horth i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact roothaanHall_matrixForm S (fockMatrix H eri (densityMatrix C)) C ε
  · exact densityMatrix_idempotent S C horth
  · exact fockMatrix_symmetric H eri hH h1 h2 h3 (densityMatrix C) (densityMatrix_symm C)
  · exact orbitalEnergy_rayleigh S (fockMatrix H eri (densityMatrix C)) C ε hRH hcol
  · exact closedShellEnergy_decomposition H eri (densityMatrix C)
  · intro Q
    exact closedShellEnergy_taylor H eri h1 h2 h3 (densityMatrix C) Q

/-! ### A concrete one-function model: non-vacuity of the assumptions -/

namespace ToyModel

/-- Core Hamiltonian of the one-function model, with matrix element `h`. -/
def H1 (h : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => h

/-- Two-electron integrals of the one-function model, all equal to `J = (00|00)`. -/
def ERI1 (J : ℝ) : ERI (Fin 1) := fun _ _ _ _ => J

/-- Unit overlap matrix of the one-function model. -/
def S1 : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1

/-- Unit coefficient matrix: one occupied orbital with unit coefficient. -/
def C1 : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1

/-- Orbital energy `ε = h + J`. -/
def eps1 (h J : ℝ) : Fin 1 → ℝ := fun _ => h + J

theorem density_C1 : densityMatrix C1 = fun _ _ => (2 : ℝ) := by
  ext μ ν
  simp [densityMatrix, C1, Matrix.mul_apply, Fin.sum_univ_one]

theorem fock_C1 (h J : ℝ) :
    fockMatrix (H1 h) (ERI1 J) (densityMatrix C1) = fun _ _ => h + J := by
  ext μ ν
  simp [fockMatrix, coulombExchange, H1, ERI1, density_C1, Fin.sum_univ_one]
  ring

theorem orthonormal_C1 : SOrthonormal S1 C1 := by
  ext i j
  have hij : i = j := Subsingleton.elim i j
  subst hij
  simp [SOrthonormal, S1, C1, Matrix.mul_apply, Fin.sum_univ_one]

theorem selfConsistent_C1 (h J : ℝ) :
    IsSelfConsistent (H1 h) (ERI1 J) S1 C1 (eps1 h J) := by
  rw [IsSelfConsistent]
  constructor
  · intro μ i
    simp [RoothaanHallEquations, fock_C1, S1, C1, eps1, Fin.sum_univ_one]
  · exact orthonormal_C1

theorem energy_C1 (h J : ℝ) :
    closedShellEnergy (densityMatrix C1) (H1 h)
        (fockMatrix (H1 h) (ERI1 J) (densityMatrix C1)) = 2 * h + J := by
  rw [closedShellEnergy_decomposition]
  simp only [traceProduct, density_C1, H1, coulombExchange, ERI1, Fin.sum_univ_one]
  norm_num
  ring

theorem idempotent_C1 :
    densityMatrix C1 * S1 * densityMatrix C1 = (2 : ℝ) • densityMatrix C1 :=
  densityMatrix_idempotent S1 C1 orthonormal_C1

/-- The two-electron contribution genuinely depends on the density: for `J ≠ 0` the Fock
matrix differs from the bare core Hamiltonian. -/
theorem fock_C1_ne (h J : ℝ) (hJ : J ≠ 0) :
    fockMatrix (H1 h) (ERI1 J) (densityMatrix C1) ≠ H1 h := by
  rw [fock_C1]
  intro hcontra
  have h := congrFun (congrFun hcontra 0) 0
  simp [H1] at h
  exact hJ h

end ToyModel

end ChemLean.Theory.RoothaanHall
