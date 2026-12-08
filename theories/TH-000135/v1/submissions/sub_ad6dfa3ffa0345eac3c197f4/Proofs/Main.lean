import Statements
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ZimmBragg

open Asymptotics Filter Polynomial

/-- The transfer matrix has the characteristic polynomial stated on the card.
转移矩阵具有理论卡给出的特征多项式。 -/
theorem transferMatrix_charpoly (σ s : ℝ) :
    TransferMatrixCharacteristicStatement σ s := by
  change (transferMatrix σ s).charpoly =
    Polynomial.X ^ 2 - Polynomial.C (1 + s) * Polynomial.X +
      Polynomial.C (s * (1 - σ))
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp [transferMatrix]
  ring

/-- Positivity of the discriminant for positive nucleation and propagation weights.
起始权重与传播权重为正时，判别式严格为正。 -/
theorem discriminant_pos {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    0 < discriminant σ s := by
  have hprod : 0 < 4 * σ * s := by positivity
  have hsquare : 0 ≤ (1 - s) ^ 2 := sq_nonneg _
  dsimp [discriminant]
  linarith

/-- The square root of the discriminant is positive.
判别式的平方根为正。 -/
theorem sqrt_discriminant_pos {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    0 < Real.sqrt (discriminant σ s) :=
  Real.sqrt_pos.2 (discriminant_pos hσ hs)

/-- Every real characteristic root is exactly one of $\lambda_\pm$, and both are roots.
每个实特征根恰为 $\lambda_\pm$ 之一，且二者均为特征根。 -/
theorem characteristicEquation_iff {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (x : ℝ) :
    characteristicEquation σ s x ↔ x = lambdaPlus σ s ∨ x = lambdaMinus σ s := by
  have hd : 0 ≤ discriminant σ s := (discriminant_pos hσ hs).le
  have hsqrt : Real.sqrt (discriminant σ s) ^ 2 = discriminant σ s :=
    Real.sq_sqrt hd
  have hfactor :
      x ^ 2 - (1 + s) * x + s * (1 - σ) =
        (x - lambdaPlus σ s) * (x - lambdaMinus σ s) := by
    dsimp [lambdaPlus, lambdaMinus]
    have hsqrt' : Real.sqrt (discriminant σ s) ^ 2 =
        (1 - s) ^ 2 + 4 * σ * s := hsqrt.trans (by rfl)
    nlinarith [hsqrt']
  rw [characteristicEquation, hfactor, mul_eq_zero]
  simp only [sub_eq_zero]

/-- The larger displayed root solves the characteristic equation.
较大的显式根满足特征方程。 -/
theorem lambdaPlus_characteristic {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    characteristicEquation σ s (lambdaPlus σ s) :=
  (characteristicEquation_iff hσ hs _).2 (Or.inl rfl)

/-- The smaller displayed root solves the characteristic equation.
较小的显式根满足特征方程。 -/
theorem lambdaMinus_characteristic {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    characteristicEquation σ s (lambdaMinus σ s) :=
  (characteristicEquation_iff hσ hs _).2 (Or.inr rfl)

/-- The two roots are distinct and ordered as stated.
两个根互异，并按题述次序严格排列。 -/
theorem lambdaMinus_lt_lambdaPlus {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    lambdaMinus σ s < lambdaPlus σ s := by
  have hsqrt := sqrt_discriminant_pos hσ hs
  dsimp [lambdaPlus, lambdaMinus]
  linarith

/-- A characteristic root supplies a nonzero right eigenvector of the transfer matrix.
每个特征根都给出转移矩阵的一个非零右本征矢。 -/
theorem transferMatrix_mulVec_eigenvector {σ s x : ℝ}
    (hx : characteristicEquation σ s x) :
    (transferMatrix σ s).mulVec (eigenvector x) = x • eigenvector x := by
  funext i
  fin_cases i
  · simp [transferMatrix, eigenvector, Matrix.mulVec]
  · simp [transferMatrix, eigenvector, Matrix.mulVec]
    dsimp [characteristicEquation] at hx
    nlinarith [hx]

/-- The eigenvector candidate is nonzero for every real root.
对任意实根，本征矢候选均非零。 -/
theorem eigenvector_ne_zero (x : ℝ) : eigenvector x ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [eigenvector] at h0

/-- The larger root has an explicit nonzero right eigenvector.
较大根具有显式非零右本征矢。 -/
theorem lambdaPlus_eigenvector {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    (transferMatrix σ s).mulVec (eigenvector (lambdaPlus σ s)) =
      lambdaPlus σ s • eigenvector (lambdaPlus σ s) ∧
    eigenvector (lambdaPlus σ s) ≠ 0 :=
  ⟨transferMatrix_mulVec_eigenvector (lambdaPlus_characteristic hσ hs),
    eigenvector_ne_zero _⟩

/-- The smaller root has an explicit nonzero right eigenvector.
较小根具有显式非零右本征矢。 -/
theorem lambdaMinus_eigenvector {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    (transferMatrix σ s).mulVec (eigenvector (lambdaMinus σ s)) =
      lambdaMinus σ s • eigenvector (lambdaMinus σ s) ∧
    eigenvector (lambdaMinus σ s) ≠ 0 :=
  ⟨transferMatrix_mulVec_eigenvector (lambdaMinus_characteristic hσ hs),
    eigenvector_ne_zero _⟩

/-- The square root exceeds $1-s$ because $4\sigma s>0$.
由于 $4\sigma s>0$，判别式平方根大于 $1-s$。 -/
theorem one_sub_lt_sqrt_discriminant {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    1 - s < Real.sqrt (discriminant σ s) := by
  have hsquare : (1 - s) ^ 2 < discriminant σ s := by
    dsimp [discriminant]
    nlinarith [mul_pos hσ hs]
  have habs : |1 - s| < Real.sqrt (discriminant σ s) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsquare
  linarith [le_abs_self (1 - s)]

/-- The Perron root is greater than one, so its displayed eigenvector has positive entries.
Perron 根大于一，因此所示本征矢各分量均为正。 -/
theorem one_lt_lambdaPlus {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    1 < lambdaPlus σ s := by
  have h := one_sub_lt_sqrt_discriminant hσ hs
  dsimp [lambdaPlus]
  linarith

/-- For $0<\sigma<1$ and $s>0$, the smaller root is also strictly positive.
当 $0<\sigma<1$ 且 $s>0$ 时，较小根也严格为正。 -/
theorem lambdaMinus_pos {σ s : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hs : 0 < s) :
    0 < lambdaMinus σ s := by
  have hd : 0 ≤ discriminant σ s := (discriminant_pos hσ hs).le
  have hsqrt : Real.sqrt (discriminant σ s) < 1 + s := by
    apply (Real.sqrt_lt hd (by linarith : 0 ≤ 1 + s)).2
    dsimp [discriminant]
    nlinarith [mul_pos hs (sub_pos.2 hσ1)]
  dsimp [lambdaMinus]
  linarith

/-- The Perron root is positive, simple, and strictly dominates the other root in modulus.
Perron 根为正、单重，并在模意义下严格支配另一根。 -/
theorem lambdaPlus_simple_perron {σ s : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hs : 0 < s) :
    PerronDominanceStatement σ s := by
  have hminus := lambdaMinus_pos hσ hσ1 hs
  have hordered := lambdaMinus_lt_lambdaPlus hσ hs
  have hplus : 0 < lambdaPlus σ s := hminus.trans hordered
  exact ⟨hminus, hordered, by rw [abs_of_pos hminus, abs_of_pos hplus]; exact hordered,
    one_lt_lambdaPlus hσ hs⟩

/-- Exact factorization of a boundary-expanded finite-chain partition function.
边界展开有限链配分函数的精确因式分解。 -/
theorem partitionFunction_factorization {σ s Cplus Cminus : ℝ}
    {Z : ℕ → ℝ} (hZ : PartitionFunctionExpansionStatement σ s Cplus Cminus Z)
    (hplus : 0 < lambdaPlus σ s) (N : ℕ) :
    Z N = lambdaPlus σ s ^ N *
      (Cplus + Cminus * (lambdaMinus σ s / lambdaPlus σ s) ^ N) := by
  rw [hZ N, spectralPartitionFunction, div_pow]
  field_simp [pow_ne_zero N hplus.ne']

/-- Exact logarithmic finite-chain correction before taking any limit.
取极限之前的精确有限链对数修正。 -/
theorem partitionFunction_log_exact {σ s Cplus Cminus : ℝ}
    {Z : ℕ → ℝ} (hZ : PartitionFunctionExpansionStatement σ s Cplus Cminus Z)
    (hplus : 0 < lambdaPlus σ s) (hCplus : 0 < Cplus) (hCminus : 0 ≤ Cminus)
    (hminus : 0 ≤ lambdaMinus σ s) (N : ℕ) :
    Real.log (Z N) = (N : ℝ) * Real.log (lambdaPlus σ s) +
      Real.log (Cplus + Cminus * (lambdaMinus σ s / lambdaPlus σ s) ^ N) := by
  have hratio : 0 ≤ lambdaMinus σ s / lambdaPlus σ s :=
    div_nonneg hminus hplus.le
  have hbracket : 0 < Cplus + Cminus * (lambdaMinus σ s / lambdaPlus σ s) ^ N := by
    have hnonneg : 0 ≤ Cminus * (lambdaMinus σ s / lambdaPlus σ s) ^ N :=
      mul_nonneg hCminus (pow_nonneg hratio N)
    linarith
  rw [partitionFunction_factorization hZ hplus N,
    Real.log_mul (pow_ne_zero N hplus.ne') hbracket.ne', Real.log_pow]

/-- The finite-chain logarithmic correction converges to the boundary-dependent constant $\log C_+$.
有限链对数修正收敛到边界依赖常数 $\log C_+$。 -/
theorem partitionFunction_logCorrection_tendsto {σ s Cplus Cminus : ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (hs : 0 < s) (hCplus : 0 < Cplus) :
    Tendsto
      (fun N : ℕ => Real.log (Cplus +
        Cminus * (lambdaMinus σ s / lambdaPlus σ s) ^ N)) atTop
      (nhds (Real.log Cplus)) := by
  have hminus := lambdaMinus_pos hσ hσ1 hs
  have hordered := lambdaMinus_lt_lambdaPlus hσ hs
  have hplus : 0 < lambdaPlus σ s := hminus.trans hordered
  have hratio0 : 0 ≤ lambdaMinus σ s / lambdaPlus σ s :=
    div_nonneg hminus.le hplus.le
  have hratio1 : lambdaMinus σ s / lambdaPlus σ s < 1 :=
    (div_lt_one hplus).2 hordered
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hratio0 hratio1
  have hsum := hpow.const_mul Cminus |>.const_add Cplus
  have hsum' :
      Tendsto
        (fun N : ℕ => Cplus +
          Cminus * (lambdaMinus σ s / lambdaPlus σ s) ^ N) atTop
        (nhds Cplus) := by
    simpa using hsum
  exact hsum'.log hCplus.ne'

/-- The logarithm has the card's $N\log\lambda_++O(1)$ form, with a convergent correction.
对数具有卡片所述 $N\log\lambda_++O(1)$ 形式，且修正项实际收敛。 -/
theorem partitionFunction_log_asymptotic {σ s Cplus Cminus : ℝ}
    {Z : ℕ → ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hs : 0 < s)
    (hZ : PartitionFunctionExpansionStatement σ s Cplus Cminus Z)
    (hCplus : 0 < Cplus) (hCminus : 0 ≤ Cminus) :
    LogCorrectionBigOStatement σ s Z ∧
      Tendsto
        (fun N : ℕ => Real.log (Z N) -
          (N : ℝ) * Real.log (lambdaPlus σ s)) atTop
        (nhds (Real.log Cplus)) := by
  have hminus := lambdaMinus_pos hσ hσ1 hs
  have hordered := lambdaMinus_lt_lambdaPlus hσ hs
  have hplus : 0 < lambdaPlus σ s := hminus.trans hordered
  have hlog := partitionFunction_logCorrection_tendsto
    (Cminus := Cminus) hσ hσ1 hs hCplus
  have hcorr :
      Tendsto
        (fun N : ℕ => Real.log (Z N) -
          (N : ℝ) * Real.log (lambdaPlus σ s)) atTop
        (nhds (Real.log Cplus)) := by
    refine Filter.Tendsto.congr' ?_ hlog
    filter_upwards [] with N
    rw [partitionFunction_log_exact hZ hplus hCplus hCminus hminus.le N]
    ring
  exact ⟨hcorr.isBigO_one ℝ, hcorr⟩

/-- The normalized logarithm of the partition function tends to $\log\lambda_+$.
配分函数的归一化对数趋于 $\log\lambda_+$。 -/
theorem normalized_log_partitionFunction_tendsto {σ s Cplus Cminus : ℝ}
    {Z : ℕ → ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hs : 0 < s)
    (hZ : PartitionFunctionExpansionStatement σ s Cplus Cminus Z)
    (hCplus : 0 < Cplus) (hCminus : 0 ≤ Cminus) :
    Tendsto (fun N : ℕ => Real.log (Z N) / (N : ℝ)) atTop
      (nhds (Real.log (lambdaPlus σ s))) := by
  have hcorr := (partitionFunction_log_asymptotic hσ hσ1 hs hZ hCplus hCminus).2
  have hzero :
      Tendsto
        (fun N : ℕ => (Real.log (Z N) -
          (N : ℝ) * Real.log (lambdaPlus σ s)) / (N : ℝ)) atTop (nhds 0) :=
    hcorr.div_atTop tendsto_natCast_atTop_atTop
  have hsum :
      Tendsto
        (fun N : ℕ => Real.log (lambdaPlus σ s) +
          (Real.log (Z N) - (N : ℝ) * Real.log (lambdaPlus σ s)) / (N : ℝ))
        atTop (nhds (Real.log (lambdaPlus σ s))) := by
    simpa using (tendsto_const_nhds.add hzero)
  refine Filter.Tendsto.congr' ?_ hsum
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hN)
  field_simp [hN0]
  ring

/-- Thermodynamic-limit free energy per residue is $-k_BT\log\lambda_+$.
热力学极限下每残基自由能为 $-k_BT\log\lambda_+$。 -/
theorem thermodynamic_freeEnergy_perResidue {σ s Cplus Cminus kB temperature : ℝ}
    {Z : ℕ → ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hs : 0 < s)
    (hZ : PartitionFunctionExpansionStatement σ s Cplus Cminus Z)
    (hCplus : 0 < Cplus) (hCminus : 0 ≤ Cminus) :
    FreeEnergyLimitStatement σ s kB temperature Z := by
  have hnormalized := normalized_log_partitionFunction_tendsto
    hσ hσ1 hs hZ hCplus hCminus
  change Tendsto
    (fun N : ℕ => (-(kB * temperature)) * (Real.log (Z N) / (N : ℝ))) atTop
    (nhds ((-(kB * temperature)) * Real.log (lambdaPlus σ s)))
  exact hnormalized.const_mul (-(kB * temperature))

/-- Different admissible boundary coefficients can give different finite-chain partition functions.
不同的可行边界系数可以给出不同的有限链配分函数，因此系数并非普适常数。 -/
theorem finite_chain_coefficients_not_universal {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    ∃ Cplus Cminus Cplus' Cminus' : ℝ,
      0 < Cplus ∧ 0 ≤ Cminus ∧ 0 < Cplus' ∧ 0 ≤ Cminus' ∧
        spectralPartitionFunction σ s Cplus Cminus 1 ≠
          spectralPartitionFunction σ s Cplus' Cminus' 1 := by
  refine ⟨1, 0, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hplus := one_lt_lambdaPlus hσ hs
  simp [spectralPartitionFunction]
  linarith

end ZimmBragg
