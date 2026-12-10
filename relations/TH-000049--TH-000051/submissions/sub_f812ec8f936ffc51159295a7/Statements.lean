/-
  ChemRelation — statements.

  Main declaration `ChemRelation.relation_holds` packages the composed result:
  the Hylleraas variational functional on the complement of the reference state
  is bounded below by right's second-order correction, attains that value at the
  real part of right's first-order state, and reproduces right's nonpositivity
  theorem at the zero test vector.  Left's `variational_upper_bound` and its
  gap-weight lemma are cited as the variational principle being reused.
-/
import Proofs
import Mathlib.Tactic.NormNum

namespace ChemRelation

open scoped ComplexInnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The composed relation: Hylleraas minimum = second-order energy, bound,
nonpositivity, and the identification with right's first-order coefficients.

  组合关系：Hylleraas 极小值等于二级能量、下界成立、非正性成立，并与 right
  一级波函数系数一致。 -/
structure Result (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι) : Prop where
  bound : ∀ t : ι → ℝ, NDPT.secondOrderEnergy E V b n ≤ hylleraas E V b n t
  attained : hylleraas E V b n (hylMinimiser E V b n)
    = NDPT.secondOrderEnergy E V b n
  nonpos : NDPT.secondOrderEnergy E V b n ≤ 0
  coeff_match : ∀ m : ι, m ≠ n →
    firstOrderCoeffReal E V b n m = hylMinimiser E V b n m
  complement : ∃ t : ι → ℝ, InComplement n t ∧ hylleraas E V b n t = 0

/-- Main theorem: under a ground reference level, nondegeneracy and reality of
the coupling elements, the two theories compose.

  主定理：在参考能级为基态、非简并、耦合矩阵元为实的条件下，两侧理论可组合。 -/
theorem relation_holds (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι)
    (hground : ∀ m, E n ≤ E m) (hnd : ∀ m, m ≠ n → E m ≠ E n)
    (hreal : ∀ m, (NDPT.matrixElement V b m n).im = 0) :
    Result E V b n where
  bound := fun t => hylleraas_ge E V b n hground hnd hreal t
  attained := hylleraas_at_minimiser E V b n hnd hreal
  nonpos := secondOrderEnergy_nonpos_via_variational E V b n hground hnd hreal
  coeff_match := fun m hm => firstOrderCoeffReal_eq E V b (hnd m hm)
  complement := ⟨fun _ => 0, zero_in_complement n, hylleraas_zero E V b n⟩

/-! ### Endpoint citations -/

/-- Left endpoint: the variational upper bound of TH-000049. -/
theorem left_variational_floor {State : Type*} (M : VAR.ExpansionModel State)
    (φ : State) (hφ : M.Admissible φ) :
    M.energy 0 ≤ M.energyExpectation φ :=
  VAR.variational_upper_bound M φ hφ

/-- Left endpoint: the nonnegative gap weight that drives the proof of
`variational_upper_bound`, and that reappears as `(E_m − E_n) t_m² ≥ 0` here. -/
theorem left_gap_pattern {State : Type*} (M : VAR.ExpansionModel State) (φ : State)
    (n : ℕ) :
    0 ≤ M.weight φ n * (M.energy n - M.energy 0) :=
  M.gap_term_nonneg φ n

/-- Right endpoint: the second-order energy is a sum over `m ≠ n`. -/
theorem right_secondOrder_shape (E : ι → ℝ) (V : H →ₗ[ℂ] H) (b : ι → H) (n : ι) :
    NDPT.secondOrderEnergy E V b n
      = ∑ m ∈ Finset.univ.erase n, ‖NDPT.matrixElement V b m n‖ ^ 2 / NDPT.levelGap E n m :=
  rfl

/-! ### Concrete witnesses (nonempty) -/

/-- Two-level instance with `E = (0,1)` and `|⟨1|V|0⟩| = 1`: the Hylleraas
functional `t² + 2t` is bounded below by `−1`, its minimum. -/
theorem witness_two_level_bound (t : ℝ) : (-1 : ℝ) ≤ t ^ 2 + 2 * t := by
  nlinarith [sq_nonneg (t + 1)]

/-- The bound is attained at `t = −1`, the first-order coefficient. -/
theorem witness_two_level_attained : ((-1 : ℝ)) ^ 2 + 2 * (-1) = -1 := by
  norm_num

/-- The zero test vector gives the value `0 ≥ −1`. -/
theorem witness_two_level_zero : (0 : ℝ) ^ 2 + 2 * 0 = 0 := by
  norm_num

/-- The complement is inhabited: the zero vector lies in it. -/
theorem witness_complement_nonempty {n : ι} :
    InComplement n (fun _ : ι => (0 : ℝ)) ∧
      ∃ t : ι → ℝ, InComplement n t :=
  ⟨zero_in_complement n, fun _ => 0, zero_in_complement n⟩

end ChemRelation
