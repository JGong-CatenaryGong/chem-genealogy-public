import Proofs

/-!
# Bridge EINSTEIN ⟷ TRK: statements

The composed statement relates the two accepted theories as follows.

* The right theory supplies the oscillator strength `f_{kn}` and the hypothesis that the
  position matrix is real hermitian (`TRK.HermitianElements`), together with the
  Thomas–Reiche–Kuhn sum rule `TRK.trk_sum_rule`.
* The left theory supplies the degeneracy-weighted detailed balance
  `g1 * B12 = g2 * B21` and the theorem that the card's absorption coefficient equals
  `B12` exactly under that balance.

**Bridge composition.** Reading the Einstein coefficients off the signed oscillator
strengths through the convention B1 (a common factor `c` times the absolute strength),
the two theories compose into a single biconditional: the Einstein detailed balance
holds exactly when the two levels have equal degeneracy.  Because the two-level
strengths differ by an overall sign, the absolute values agree (B2), and the balance
becomes a cancellation of a nonzero common factor (B3, B4).

**Sum-rule discharge.** On two levels the sum rule `∑_k f_{kn} = 1` of the right theory,
applied at `n = 0` with the diagonal term `f_{0,0} = 0`, forces `f_{1,0} = 1`; hence B3 is
not an extra physical assumption but a consequence of the right theory's premise
`CanonicalCommutator` (itself an open premise gap of that theory, recorded in the
report).

**Where the two theories genuinely part.** The sum rule is a statement about the total
strength of *all* transitions out of a level; detailed balance is a statement about the
*relative* weights of a single pair.  A truncated or diagonal-only position matrix
satisfies neither, and a pair of coefficients with zero strength satisfies the balance
trivially for any degeneracies — the bridge therefore needs B3, and the relation is a
conditional composition rather than an equivalence of the two theories.
-/

namespace ChemRelation

open ChemLean.Kernel

/-- **Main composed statement.**  Given the bridge premises (real hermiticity B2, a
nonzero convention factor B1, a nonvanishing upward strength B3 and nonzero degeneracies
B4), Einstein's detailed balance between the two induced coefficients is equivalent to
equality of the degeneracies, and the card's absorption coefficient equals the induced
absorption coefficient under exactly the same condition.

主复合声明：在桥前提（实厄米性 B2、非零约定因子 B1、非零向上振子强度 B3、非零简并度 B4）下，
两个诱导系数之间的 Einstein 细平衡等价于简并度相等；卡片定义的吸收系数也恰在同一条件下
等于诱导的吸收系数。 -/
def Result (c me hbarSq : ℝ) (E : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) (g1 g2 : ℝ) : Prop :=
  HermitianPosition x → c ≠ 0 → NonvanishingStrength me hbarSq E x →
    NonzeroDegeneracies g1 g2 →
      (Einstein.detailedBalance g1 g2 (absorptionStrength c me hbarSq E x)
          (emissionStrength c me hbarSq E x) ↔ g1 = g2) ∧
      (Einstein.absorptionCoefficient g1 g2 (emissionStrength c me hbarSq E x)
          = absorptionStrength c me hbarSq E x ↔ g1 = g2)

/-- The main composed statement holds.

主复合声明成立。 -/
theorem Result_proof (c me hbarSq : ℝ) (E : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ)
    (g1 g2 : ℝ) : Result c me hbarSq E x g1 g2 := by
  intro hx hc hf hdeg
  have hbal := detailedBalance_iff_eq (g1 := g1) (g2 := g2) hx hc hf
  refine ⟨hbal, ?_⟩
  exact (Einstein.absorptionCoefficient_eq_iff hdeg.1).trans hbal

/-- **Sum-rule discharge.**  If the canonical double-commutator premise of the right
theory holds at the initial level `n = 0`, then the upward oscillator strength of the
two-level system equals one and in particular does not vanish; the bridge premise B3 is
therefore a consequence of the right theory's own premise rather than an extra physical
assumption.

求和定则消解：若右理论的正则双对易子前提在初始能级 `n = 0` 成立，则两能级体系的向上振子强度
等于 1，特别地不为零；因此桥前提 B3 是右理论自身前提的推论，而不是额外的物理假设。 -/
theorem strength_eq_one_of_sum_rule {me hbarSq : ℝ} {E : Fin 2 → ℝ}
    {x : Fin 2 → Fin 2 → ℝ} (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    (hcanon : TRK.CanonicalCommutator me hbarSq E x 0) :
    TRK.oscillatorStrength me hbarSq E x 1 0 = 1 := by
  have h1 : TRK.trkSum me hbarSq E x 0 = 1 := TRK.trk_sum_rule E x 0 hme hh hcanon
  have hexp : TRK.trkSum me hbarSq E x 0
      = TRK.oscillatorStrength me hbarSq E x 0 0
        + TRK.oscillatorStrength me hbarSq E x 1 0 := by
    unfold TRK.trkSum
    rw [Fin.sum_univ_two]
  have h00 : TRK.oscillatorStrength me hbarSq E x 0 0 = 0 := by
    unfold TRK.oscillatorStrength
    ring
  linarith

/-- The nonvanishing strength premise B3 is discharged by the sum rule.

桥前提 B3 由求和定则消解。 -/
theorem nonvanishingStrength_of_sum_rule {me hbarSq : ℝ} {E : Fin 2 → ℝ}
    {x : Fin 2 → Fin 2 → ℝ} (hme : me ≠ 0) (hh : hbarSq ≠ 0)
    (hcanon : TRK.CanonicalCommutator me hbarSq E x 0) :
    NonvanishingStrength me hbarSq E x := by
  unfold NonvanishingStrength
  rw [strength_eq_one_of_sum_rule hme hh hcanon]
  norm_num

/-! ### Concrete witnesses

The witness data are the non-dimensionalised values `me = 1`, `ℏ² = 2`, `E = (0, 2)` and
the real hermitian position matrix `x = [[0, 1], [1, 0]]`, for which the upward strength is
`f_{1,0} = 2` and the downward strength is `f_{0,1} = -2`.  The common factor of the
convention B1 is `c = 1`.
-/

/-- Energies of the two-level witness: `E 0 = 0`, `E 1 = 2`.

见证的两能级能量：`E 0 = 0`、`E 1 = 2`。 -/
def witnessE : Fin 2 → ℝ := ![0, 2]

/-- Position matrix of the witness: zero diagonal, unit off-diagonal entries.

见证的位置矩阵：对角为零、非对角为一。 -/
def witnessX : Fin 2 → Fin 2 → ℝ := !![0, 1; 1, 0]

/-- Position matrix of the forbidden (fully diagonal) case: identically zero
off-diagonal entries.

禁戒（完全对角）情形的位置矩阵：非对角元恒为零。 -/
def zeroX : Fin 2 → Fin 2 → ℝ := fun _ _ => 0

/-- **Witness (equal degeneracies).**  With `g1 = g2 = 1` the composed balance holds and
the card's absorption coefficient equals the induced one; both sides equal `2`.

见证（简并度相等）：取 `g1 = g2 = 1` 时复合平衡成立，卡片吸收系数等于诱导吸收系数，两侧都为 2。 -/
theorem witness_equal_degeneracies :
    Einstein.detailedBalance 1 1 (absorptionStrength 1 1 2 witnessE witnessX)
        (emissionStrength 1 1 2 witnessE witnessX) ∧
      Einstein.absorptionCoefficient 1 1 (emissionStrength 1 1 2 witnessE witnessX)
        = absorptionStrength 1 1 2 witnessE witnessX := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [Einstein.detailedBalance, Einstein.absorptionCoefficient,
      absorptionStrength, emissionStrength, bFromStrength, TRK.oscillatorStrength,
      witnessE, witnessX]

/-- **Witness (unequal degeneracies fail).**  With `g1 = 2`, `g2 = 1` the composed
detailed balance fails: the left side is `4` while the right side is `2`.

见证（简并度不等则失败）：取 `g1 = 2`、`g2 = 1` 时复合细平衡不成立，左侧为 4、右侧为 2。 -/
theorem witness_unequal_fails :
    ¬ Einstein.detailedBalance 2 1 (absorptionStrength 1 1 2 witnessE witnessX)
        (emissionStrength 1 1 2 witnessE witnessX) := by
  norm_num [Einstein.detailedBalance, absorptionStrength, emissionStrength, bFromStrength,
    TRK.oscillatorStrength, witnessE, witnessX]

/-- **Witness (forbidden transition, vacuous balance).**  With a vanishing position
matrix both induced coefficients vanish, so the detailed balance holds for every pair of
degeneracies; the bridge premise B3 is exactly what excludes this degenerate case.

见证（禁戒跃迁，平衡退化）：位置矩阵恒为零时两个诱导系数都为零，因此对任意简并度对细平衡都成立；
桥前提 B3 正是为排除这一退化情形。 -/
theorem witness_forbidden (g1 g2 : ℝ) :
    Einstein.detailedBalance g1 g2 (absorptionStrength 1 1 2 witnessE zeroX)
      (emissionStrength 1 1 2 witnessE zeroX) := by
  simp [Einstein.detailedBalance, absorptionStrength, emissionStrength, bFromStrength,
    TRK.oscillatorStrength, zeroX]

/-- The witness position matrix is real hermitian, so premise B2 is satisfiable.

见证位置矩阵满足实厄米性，因此桥前提 B2 可满足。 -/
theorem witness_hermitian : HermitianPosition witnessX := by
  intro k n
  fin_cases k <;> fin_cases n <;> norm_num [witnessX]

/-- **Non-vacuity of the composition.**  There is data for which both the bridge premises
and the composed biconditional hold with a nonzero induced coefficient.

复合的非空性：存在数据使桥前提与复合双条件都成立，且诱导系数非零。 -/
theorem witness_nonvacuous :
    ∃ (x : Fin 2 → Fin 2 → ℝ) (g1 g2 : ℝ),
      HermitianPosition x ∧ NonvanishingStrength 1 2 witnessE x ∧
        Einstein.detailedBalance g1 g2 (absorptionStrength 1 1 2 witnessE x)
          (emissionStrength 1 1 2 witnessE x) ∧
        absorptionStrength 1 1 2 witnessE x ≠ 0 := by
  refine ⟨witnessX, 1, 1, witness_hermitian, ?_, witness_equal_degeneracies.1, ?_⟩
  · unfold NonvanishingStrength
    norm_num [TRK.oscillatorStrength, witnessE, witnessX]
  · norm_num [absorptionStrength, bFromStrength, TRK.oscillatorStrength, witnessE, witnessX]

end ChemRelation
