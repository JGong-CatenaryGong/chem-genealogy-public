/-
关系陈述与见证 / Relation statements and witnesses.
-/
import Definitions

namespace ChemRelation

/-- **主声明。** 在二聚体桥前提下，两侧的谱谓词等价；锥形交叉能隙等于
Hückel 配对能级 `α + β` 与 `α - β` 的绝对间隔；并且这两个能级的 π 能量
资格等价。桥前提在 `ChemRelation.dimer_embedding` 中显式消解。

**Main declaration.** Under the dimer bridge, the spectral predicates agree,
the conical-intersection gap is the absolute separation of the paired Hückel
levels `α + β` and `α - β`, and the two paired levels have equivalent π-energy
status. The bridge is explicitly discharged by `ChemRelation.dimer_embedding`. -/
theorem Result (α β E : ℝ) (hbridge : bridgePremise α β) :
    (CI.IsEigenvalue α β α E ↔ ALTPT.IsPiEnergy dimerFramework α β E) ∧
      CI.gap α β α = pairedSeparation α β ∧
      (ALTPT.IsPiEnergy dimerFramework α β (α + β) ↔
        ALTPT.IsPiEnergy dimerFramework α β (α - β)) := by
  constructor
  · rw [CI.isEigenvalue_iff_charDet]
    unfold ALTPT.IsPiEnergy ALTPT.IsSecularRoot ALTPT.secDet
    have hb : ALTPT.huckelMatrix dimerFramework α β = CI.hamiltonian α β α := hbridge
    unfold CI.charDet
    rw [hb]
    have hmat : E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - CI.hamiltonian α β α =
        -(CI.hamiltonian α β α - E • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      abel
    rw [hmat, Matrix.det_neg]
    simp
  · constructor
    · rw [CI.gap_formula]
      unfold pairedSeparation
      simp only [sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_add]
      rw [show α + β - (α - β) = 2 * β by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hs : (4 : ℝ) * β ^ 2 = (2 * |β|) ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
      rw [hs, Real.sqrt_sq (by positivity)]
    · simpa using ALTPT.alternant_piEnergy_pairing dimerFramework α β 1

/-- 非空具体见证：`α = 0, β = 1, E = 1`。两侧都识别能级 `1`，其配对能级为
`-1`，能隙为 `2`。
Nonempty concrete witness: `α = 0, β = 1, E = 1`. Both sides identify level `1`,
its partner is `-1`, and the gap is `2`. -/
theorem witness :
    CI.IsEigenvalue 0 1 0 1 ∧
    ALTPT.IsPiEnergy dimerFramework 0 1 1 ∧
    ALTPT.IsPiEnergy dimerFramework 0 1 (-1) ∧
    CI.gap 0 1 0 = 2 := by
  have hb : bridgePremise 0 1 := dimer_embedding 0 1
  have hr := Result 0 1 1 hb
  have hupper : CI.IsEigenvalue 0 1 0 1 := by
    simpa [CI.upperEigenvalue, CI.meanEnergy, CI.eigenSqrt] using
      CI.upper_isEigenvalue 0 1 0
  have hpi : ALTPT.IsPiEnergy dimerFramework 0 1 1 := hr.1.mp hupper
  have hp : ALTPT.IsPiEnergy dimerFramework 0 1 1 ↔
      ALTPT.IsPiEnergy dimerFramework 0 1 (-1) := by
    simpa using hr.2.2
  refine ⟨hupper, hpi, hp.mp hpi, ?_⟩
  rw [hr.2.1]
  norm_num [pairedSeparation]

/-- 排除点：一般的锥形交叉二态矩阵不必是 Hückel 二聚体。矩阵
`[[3,2],[2,0]]` 的两个对角元不同，因此不能由任何 `α, β` 得到。
Exclusion point: a general conical-intersection matrix need not be a Hückel
dimer. The matrix `[[3,2],[2,0]]` has unequal diagonal entries and hence is not
obtained from any `α, β`. -/
theorem general_matrix_not_dimer :
    ¬ ∃ α β : ℝ, CI.hamiltonian 3 2 0 = ALTPT.huckelMatrix dimerFramework α β := by
  rintro ⟨α, β, h⟩
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  norm_num [CI.hamiltonian, dimerFramework, ALTPT.huckelMatrix,
    ALTPT.huckelMatrixOf, dimerBond] at h00 h11
  linarith

/-- 零耦合边界：当 `β = 0` 时锥形交叉能隙为零，而两个配对能级都退化为 `α`。
Zero-coupling boundary: at `β = 0` the gap vanishes and both paired levels
collapse to `α`. -/
theorem zero_coupling_boundary (α : ℝ) :
    CI.gap α 0 α = 0 ∧ α + (0 : ℝ) = α - 0 := by
  constructor
  · rw [CI.degeneracy_criterion]
    exact ⟨rfl, rfl⟩
  · ring

end ChemRelation
