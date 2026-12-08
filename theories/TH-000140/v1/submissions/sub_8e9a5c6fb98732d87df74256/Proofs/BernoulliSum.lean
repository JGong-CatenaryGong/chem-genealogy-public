/-
  Theory TH-000140 — DECAYSTAT（独立核衰变的二项统计 /
  Binomial Statistics of Independent Nuclear Decays）
  Proofs/BernoulliSum.lean — 独立 Bernoulli 变量之和服从二项分布。

  【中文】本模块在典范样本空间 `Fin N → ℕ` 上建立柱集分解，得到乘积 Bernoulli 测度下坐标之和的
  分布：
  * 对任意参数族 $q:\mathrm{Fin}\,N\to[0,1]$，给出事件 $\{\sum_i x_i=k\}$ 的柱集测度和公式；
  * 当所有参数相同（$q_i\equiv p$）时，坐标之和 $\sum_i x_i$ 的前推移等于 Mathlib 的二项分布
    `Bin(N, p)`（`hasLaw_pi_bernoulli_sum`）；
  * 当两个独立 Bernoulli 变量参数不同（$1/2$ 与 $3/4$）时，其和不服从任何二项分布 `Bin(2, q)`
    （`two_bernoulli_sum_not_binomial`），供检查“相同衰变常数”假设的必要性。
  本模块是一般测度论陈述，不涉及衰变模型。

  【English】This module develops a cylinder decomposition on the canonical sample space
  `Fin N → ℕ` for the distribution of the coordinate sum under a product Bernoulli measure:
  * for an arbitrary parameter family $q:\mathrm{Fin}\,N\to[0,1]$, it expresses the probability
    of $\{\sum_i x_i=k\}$ as a sum over $k$-element cylinders;
  * when all parameters coincide ($q_i\equiv p$), the pushforward of $\sum_i x_i$ equals
    Mathlib's binomial distribution `Bin(N, p)` (`hasLaw_pi_bernoulli_sum`);
  * when two independent Bernoulli variables have different parameters ($1/2$ and $3/4$),
    their sum follows no binomial distribution `Bin(2, q)` (`two_bernoulli_sum_not_binomial`),
    used to verify the necessity of the common-decay-constant hypothesis.
  The module is a general measure-theoretic statement independent of the decay model.
-/
import Definitions

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal unitInterval
open MeasureTheory Measure Set ProbabilityTheory

namespace DECAYSTAT

namespace BernoulliSum

/-- 取值为 $0$ 或 $1$ 的向量全体。
    The set of $0$-$1$-valued vectors. -/
def zeroOne {N : ℕ} : Set (Fin N → ℕ) := Set.pi univ (fun _ => ({0, 1} : Set ℕ))

/-- 柱集：坐标 $i$ 在 $i\in T$ 时等于 $1$，否则等于 $0$。
    Cylinder: coordinate $i$ equals `1` when $i ∈ T` and `0` otherwise. -/
def cylinder {N : ℕ} (T : Finset (Fin N)) : Set (Fin N → ℕ) :=
  Set.pi univ (fun i => if i ∈ T then ({1} : Set ℕ) else {0})

theorem mem_cylinder_iff {N : ℕ} (T : Finset (Fin N)) {x : Fin N → ℕ} :
    x ∈ cylinder T ↔ ∀ i, x i = if i ∈ T then 1 else 0 := by
  rw [cylinder, Set.mem_univ_pi]
  constructor
  · intro h i
    have hi' := h i
    by_cases hi : i ∈ T <;> simpa [hi] using hi'
  · intro h i
    by_cases hi : i ∈ T <;> simp [hi, h i]

theorem mem_cylinder {N : ℕ} (T : Finset (Fin N)) {x : Fin N → ℕ} (hx : x ∈ cylinder T)
    (i : Fin N) : x i = if i ∈ T then 1 else 0 :=
  (mem_cylinder_iff T).mp hx i

theorem measurableSet_zeroOne {N : ℕ} : MeasurableSet (zeroOne : Set (Fin N → ℕ)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_singleton _ |>.union (measurableSet_singleton _)

theorem measurableSet_cylinder {N : ℕ} (T : Finset (Fin N)) : MeasurableSet (cylinder T) := by
  unfold cylinder
  refine MeasurableSet.univ_pi fun i => ?_
  by_cases hi : i ∈ T
  · simp only [hi, ite_true]; exact measurableSet_singleton _
  · simp only [hi, ite_false]; exact measurableSet_singleton _

/-- 乘积 Bernoulli 测度（参数族 `q`）集中于 $0$-$1$ 向量。
    A product of Bernoulli measures (with parameter family `q`) is concentrated on
    $0$-$1$ vectors. -/
theorem measure_zeroOne_compl_family {N : ℕ} (q : Fin N → I) :
    (Measure.pi fun i => Ber(1, 0, q i)) (zeroOne)ᶜ = 0 := by
  have h2 : (Measure.pi fun i => Ber(1, 0, q i)) zeroOne = 1 := by
    rw [zeroOne, Measure.pi_pi]
    simp
  rw [measure_compl measurableSet_zeroOne (measure_lt_top _ _).ne]
  simp [h2]

theorem filter_univ_mem {N : ℕ} (T : Finset (Fin N)) :
    Finset.univ.filter (fun i => i ∈ T) = T := by
  ext i; simp

theorem filter_univ_notMem {N : ℕ} (T : Finset (Fin N)) :
    Finset.univ.filter (fun i => i ∉ T) = Tᶜ := by
  ext i; simp

theorem sum_ite_mem {N : ℕ} (T : Finset (Fin N)) :
    ∑ i, (if i ∈ T then (1 : ℕ) else 0) = T.card := by
  rw [Finset.sum_boole, filter_univ_mem]; simp

/-- 柱集在参数族 `q` 的乘积 Bernoulli 测度下的测度：
    每个属于 `T` 的坐标贡献 $q_i$，其余坐标贡献 $1-q_i$。
    Measure of a cylinder under the product Bernoulli measure with parameter family `q`:
    each coordinate in `T` contributes $q_i$ and every other coordinate contributes $1-q_i$. -/
theorem measure_cylinder_family {N : ℕ} (q : Fin N → I) (T : Finset (Fin N)) :
    (Measure.pi fun i => Ber(1, 0, q i)) (cylinder T)
      = ENNReal.ofReal (∏ i, if i ∈ T then ((q i : I) : ℝ) else 1 - ((q i : I) : ℝ)) := by
  have hb1 (i : Fin N) : Ber((1 : ℕ), 0, q i) {1} = ENNReal.ofReal ((q i : I) : ℝ) := by
    rw [show Ber((1 : ℕ), 0, q i) {1} = unitInterval.toNNReal (q i) from by simp,
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  have hb0 (i : Fin N) : Ber((1 : ℕ), 0, q i) {0} = ENNReal.ofReal (1 - ((q i : I) : ℝ)) := by
    rw [show Ber((1 : ℕ), 0, q i) {0} = unitInterval.toNNReal (σ (q i)) from by simp,
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    rfl
  have step : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Ber((1 : ℕ), 0, q i) (if i ∈ T then ({1} : Set ℕ) else {0})
        = (if i ∈ T then ENNReal.ofReal ((q i : I) : ℝ)
          else ENNReal.ofReal (1 - ((q i : I) : ℝ))) := by
    intro i _
    by_cases hi : i ∈ T
    · simp only [hi, ite_true, hb1]
    · simp only [hi, ite_false, hb0]
  have step2 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      (if i ∈ T then ENNReal.ofReal ((q i : I) : ℝ) else ENNReal.ofReal (1 - ((q i : I) : ℝ)))
        = ENNReal.ofReal (if i ∈ T then ((q i : I) : ℝ) else 1 - ((q i : I) : ℝ)) := by
    intro i _
    split_ifs <;> rfl
  rw [cylinder, Measure.pi_pi, Finset.prod_congr rfl step, Finset.prod_congr rfl step2,
    ENNReal.ofReal_prod_of_nonneg]
  intro i _
  by_cases hi : i ∈ T <;> simp [hi, unitInterval.nonneg, sub_nonneg.2 (unitInterval.le_one _)]

/-- 在 $0$-$1$ 向量上，坐标之和等于 $k$ 当且仅当向量恰好在某个 $|T|=k$ 的子集 $T$ 上取 $1$。
    On $0$-$1$ vectors, the coordinate sum equals $k$ exactly on the cylinders with
    $|T|=k$. -/
theorem sum_eq_zeroOne_inter_eq_iUnion {N k : ℕ} :
    {x : Fin N → ℕ | ∑ i, x i = k} ∩ zeroOne
      = ⋃ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)), cylinder T := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hs, hx⟩
    have hx01 : ∀ i, x i = 0 ∨ x i = 1 := fun i => by simpa using Set.mem_univ_pi.1 hx i
    refine ⟨Finset.univ.filter (fun i => x i = 1),
      Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
    · rw [Finset.card_filter]
      rw [Finset.sum_congr rfl (fun i _ => ?_)]
      · exact hs
      · rcases hx01 i with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp
    · refine Set.mem_univ_pi.2 fun i => ?_
      by_cases hi : x i = 1
      · simp [hi]
      · rcases hx01 i with h0 | h1
        · simp [h0]
        · exact absurd h1 hi
  · rintro ⟨T, hT, hxT⟩
    have hmem : T.card = k := (Finset.mem_powersetCard.1 hT).2
    constructor
    · rw [Finset.sum_congr rfl (fun i _ => mem_cylinder T hxT i), sum_ite_mem]
      exact hmem
    · refine Set.mem_univ_pi.2 fun i => ?_
      rw [mem_cylinder T hxT i]
      by_cases hi : i ∈ T
      · simp [hi]
      · simp [hi]

/-- 坐标和事件的测度分解：$\{\sum_i x_i=k\}$ 的测度等于所有 $|T|=k$ 的柱集测度之和
    （与参数族无关的几何分解）。
    Measure decomposition of the coordinate-sum event: the measure of $\{\sum_i x_i=k\}$
    equals the sum of the measures of the cylinders with $|T|=k$
    (a geometric decomposition independent of the parameters). -/
theorem measure_sum_eq_sum_cylinders {N k : ℕ} (q : Fin N → I) :
    (Measure.pi fun i => Ber(1, 0, q i)) {x : Fin N → ℕ | ∑ i, x i = k}
      = ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
          (Measure.pi fun i => Ber(1, 0, q i)) (cylinder T) := by
  have hS : Measurable (fun x : Fin N → ℕ => ∑ i, x i) := by fun_prop
  have hm : MeasurableSet {x : Fin N → ℕ | ∑ i, x i = k} := hS (measurableSet_singleton k)
  have hdj : Disjoint ({x : Fin N → ℕ | ∑ i, x i = k} ∩ zeroOne)
      ({x : Fin N → ℕ | ∑ i, x i = k} ∩ zeroOneᶜ) :=
    Set.disjoint_left.2 fun y hy hy' => hy'.2 hy.2
  have hsplit : (Measure.pi fun i => Ber(1, 0, q i)) {x : Fin N → ℕ | ∑ i, x i = k}
      = (Measure.pi fun i => Ber(1, 0, q i))
          ({x : Fin N → ℕ | ∑ i, x i = k} ∩ zeroOne) := by
    have h0 : (Measure.pi fun i => Ber(1, 0, q i))
        ({x : Fin N → ℕ | ∑ i, x i = k} ∩ zeroOneᶜ) = 0 :=
      Measure.mono_null (fun y hy => hy.2) (measure_zeroOne_compl_family q)
    have key : (Measure.pi fun i => Ber(1, 0, q i))
        (({x : Fin N → ℕ | ∑ i, x i = k} ∩ zeroOne) ∪ ({x : Fin N → ℕ | ∑ i, x i = k} ∩ zeroOneᶜ))
        = (Measure.pi fun i => Ber(1, 0, q i))
            ({x : Fin N → ℕ | ∑ i, x i = k} ∩ zeroOne)
          + (Measure.pi fun i => Ber(1, 0, q i))
            ({x : Fin N → ℕ | ∑ i, x i = k} ∩ zeroOneᶜ) :=
      measure_union hdj (hm.inter measurableSet_zeroOne.compl)
    rw [Set.inter_union_compl] at key
    rw [key, h0, add_zero]
  have hdisj : ((Finset.powersetCard k (Finset.univ : Finset (Fin N)) : Finset (Finset (Fin N))) :
      Set (Finset (Fin N))).PairwiseDisjoint (cylinder (N := N)) := by
    intro T hT T' hT' hne
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have hex : ∃ i : Fin N, ¬(i ∈ T ↔ i ∈ T') := by
      by_contra h
      push Not at h
      exact hne (Finset.ext fun i => h i)
    obtain ⟨i, hi⟩ := hex
    by_cases hiT : i ∈ T
    · by_cases hiT' : i ∈ T'
      · simp [hiT, hiT'] at hi
      · have h1 : x i = 1 := by rw [mem_cylinder T hx i]; simp [hiT]
        have h2 : x i = 0 := by rw [mem_cylinder T' hx' i]; simp [hiT']
        rw [h1] at h2; norm_num at h2
    · by_cases hiT' : i ∈ T'
      · have h1 : x i = 1 := by rw [mem_cylinder T' hx' i]; simp [hiT']
        have h2 : x i = 0 := by rw [mem_cylinder T hx i]; simp [hiT]
        rw [h1] at h2; norm_num at h2
      · simp [hiT, hiT'] at hi
  rw [hsplit, sum_eq_zeroOne_inter_eq_iUnion,
    measure_biUnion_finset hdisj (fun T _ => measurableSet_cylinder T)]

/-- 常数参数下的柱集测度：$p^{|T|}(1-p)^{N-|T|}$。
    Cylinder measure for a constant parameter: $p^{|T|}(1-p)^{N-|T|}$. -/
theorem measure_cylinder {N : ℕ} (p : I) (T : Finset (Fin N)) :
    (Measure.pi fun _ : Fin N => Ber(1, 0, p)) (cylinder T)
      = ENNReal.ofReal ((p : ℝ) ^ T.card * (1 - (p : ℝ)) ^ (N - T.card)) := by
  have h : (Measure.pi fun _ : Fin N => Ber(1, 0, p)) (cylinder T)
      = ENNReal.ofReal (∏ i, if i ∈ T then ((p : I) : ℝ) else 1 - ((p : I) : ℝ)) :=
    measure_cylinder_family (fun _ : Fin N => p) T
  rw [h, Finset.prod_ite, filter_univ_mem, filter_univ_notMem, Finset.prod_const,
    Finset.prod_const, Finset.card_compl, Fintype.card_fin]

/-- 独立 Bernoulli 之和的前推移等于二项分布：
    $(\bigotimes_i \mathrm{Ber}(1,0,p))$ 经 $x\mapsto\sum_i x_i$ 的前推移是 `Bin(N, p)`。
    The pushforward of the product Bernoulli measure under the coordinate sum is the
    binomial distribution `Bin(N, p)`. -/
theorem pi_bernoulli_map_sum {N : ℕ} (p : I) :
    (Measure.pi fun _ : Fin N => Ber(1, 0, p)).map (fun x : Fin N → ℕ => ∑ i, x i) = Bin(N, p) := by
  refine ext_of_singleton fun k => ?_
  have hS : Measurable (fun x : Fin N → ℕ => ∑ i, x i) := by fun_prop
  rw [Measure.map_apply hS (measurableSet_singleton k)]
  show (Measure.pi fun _ : Fin N => Ber(1, 0, p)) {x : Fin N → ℕ | ∑ i, x i = k} = _
  rw [binomial_singleton]
  have hdec : (Measure.pi fun _ : Fin N => Ber(1, 0, p)) {x : Fin N → ℕ | ∑ i, x i = k}
      = ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
          (Measure.pi fun _ : Fin N => Ber(1, 0, p)) (cylinder T) :=
    measure_sum_eq_sum_cylinders (fun _ : Fin N => p) (k := k)
  rw [hdec]
  calc _
      = ∑ _T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin N)),
          ENNReal.ofReal ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (N - k)) :=
        Finset.sum_congr rfl fun T hT => by
          rw [measure_cylinder p T, (Finset.mem_powersetCard.1 hT).2]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          mul_assoc]

/-! ### 两个参数不同的独立 Bernoulli 变量
    Two independent Bernoulli variables with different parameters -/

theorem powersetCard_one_two :
    (Finset.powersetCard 1 (Finset.univ : Finset (Fin 2)))
      = ({({0} : Finset (Fin 2)), {1}} : Finset (Finset (Fin 2))) := by
  ext T
  constructor
  · intro hT
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hT
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hcard
    fin_cases a <;> simp
  · intro hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl <;> exact Finset.mem_powersetCard.2 ⟨by simp, by simp⟩

theorem univ_eq_two : ({0, 1} : Finset (Fin 2)) = Finset.univ := by
  ext x
  fin_cases x <;> simp

theorem powersetCard_two_two :
    (Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)))
      = ({({0, 1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by
  ext T
  constructor
  · intro hT
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.1 hT
    have h2 : T = ({0, 1} : Finset (Fin 2)) := by
      rw [Finset.eq_univ_of_card T (by simpa [Finset.card_univ, Fintype.card_fin] using hcard),
        univ_eq_two]
    exact Finset.mem_singleton.2 h2
  · intro hT
    rw [Finset.mem_singleton.1 hT, univ_eq_two]
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by simp⟩

/-- 两个参数为 `q0`、`q1` 的独立 Bernoulli 变量之和等于 $1$ 的概率为
    $q_0(1-q_1)+q_1(1-q_0)$。
    The probability that the sum of two independent Bernoulli variables with parameters
    `q0`, `q1` equals $1$ is $q_0(1-q_1)+q_1(1-q_0)$. -/
theorem measure_sum_one_two (q0 q1 : I) :
    (Measure.pi fun i : Fin 2 => Ber(1, 0, ![q0, q1] i)) {x : Fin 2 → ℕ | ∑ i, x i = 1}
      = ENNReal.ofReal (((q0 : I) : ℝ) * (1 - ((q1 : I) : ℝ))
          + ((q1 : I) : ℝ) * (1 - ((q0 : I) : ℝ))) := by
  rw [measure_sum_eq_sum_cylinders, powersetCard_one_two, Finset.sum_insert,
    Finset.sum_singleton, measure_cylinder_family, measure_cylinder_family]
  · have hn0 : (0 : ℝ) ≤ ((q0 : I) : ℝ) * (1 - ((q1 : I) : ℝ)) :=
      mul_nonneg (unitInterval.nonneg _) (sub_nonneg.2 (unitInterval.le_one _))
    have hn1 : (0 : ℝ) ≤ ((q1 : I) : ℝ) * (1 - ((q0 : I) : ℝ)) :=
      mul_nonneg (unitInterval.nonneg _) (sub_nonneg.2 (unitInterval.le_one _))
    have e0 : (∏ i, if i ∈ ({0} : Finset (Fin 2)) then ((![q0, q1] i : I) : ℝ)
        else 1 - ((![q0, q1] i : I) : ℝ)) = ((q0 : I) : ℝ) * (1 - ((q1 : I) : ℝ)) := by
      simp [Fin.prod_univ_two]
    have e1 : (∏ i, if i ∈ ({1} : Finset (Fin 2)) then ((![q0, q1] i : I) : ℝ)
        else 1 - ((![q0, q1] i : I) : ℝ)) = ((q1 : I) : ℝ) * (1 - ((q0 : I) : ℝ)) := by
      simp [Fin.prod_univ_two, mul_comm]
    rw [e0, e1, ← ENNReal.ofReal_add hn0 hn1]
  · simp

/-- 两个参数为 `q0`、`q1` 的独立 Bernoulli 变量之和等于 $2$ 的概率为 $q_0q_1$。
    The probability that the sum of two independent Bernoulli variables with parameters
    `q0`, `q1` equals $2$ is $q_0q_1$. -/
theorem measure_sum_two_two (q0 q1 : I) :
    (Measure.pi fun i : Fin 2 => Ber(1, 0, ![q0, q1] i)) {x : Fin 2 → ℕ | ∑ i, x i = 2}
      = ENNReal.ofReal (((q0 : I) : ℝ) * ((q1 : I) : ℝ)) := by
  rw [measure_sum_eq_sum_cylinders, powersetCard_two_two, Finset.sum_singleton,
    measure_cylinder_family]
  have e0 : (∏ i, if i ∈ ({0, 1} : Finset (Fin 2)) then ((![q0, q1] i : I) : ℝ)
      else 1 - ((![q0, q1] i : I) : ℝ)) = ((q0 : I) : ℝ) * ((q1 : I) : ℝ) := by
    simp [Fin.prod_univ_two]
  rw [e0]

end BernoulliSum

/-- $N$ 个相互独立、参数为 $p$ 的 Bernoulli 变量之和服从二项分布 `Bin(N, p)`
    （以 Mathlib 的 `HasLaw` 表述，样本空间为 `Fin N → ℕ`）。
    The sum of $N$ independent Bernoulli(`p`) variables has the binomial law `Bin(N, p)`
    (stated with Mathlib's `HasLaw` on the sample space `Fin N → ℕ`). -/
theorem hasLaw_pi_bernoulli_sum (N : ℕ) (p : I) :
    HasLaw (fun x : Fin N → ℕ => ∑ i, x i) (Bin(N, p))
      (Measure.pi fun _ : Fin N => Ber(1, 0, p)) where
  aemeasurable := by
    refine Measurable.aemeasurable ?_
    fun_prop
  map_eq := BernoulliSum.pi_bernoulli_map_sum p

/-- 参数 $1/2$ 与 $3/4$ 的两个独立 Bernoulli 变量之和不服从任何二项分布 `Bin(2, q)`：
    若服从，则 $q^2=3/8$ 且 $2q(1-q)=1/2$，两者不相容。
    The sum of two independent Bernoulli variables with parameters $1/2$ and $3/4$ has no
    binomial law `Bin(2, q)`: otherwise $q^2=3/8$ and $2q(1-q)=1/2$, which are incompatible. -/
theorem two_bernoulli_sum_not_binomial (q0 q1 q : I) (h0 : ((q0 : I) : ℝ) = 1 / 2)
    (h1 : ((q1 : I) : ℝ) = 3 / 4) :
    ¬ HasLaw (fun x : Fin 2 → ℕ => ∑ i, x i) (Bin(2, q))
      (Measure.pi fun i : Fin 2 => Ber(1, 0, ![q0, q1] i)) := by
  intro h
  have hq0 : (0 : ℝ) ≤ ((q : I) : ℝ) := unitInterval.nonneg q
  have hq1 : ((q : I) : ℝ) ≤ 1 := unitInterval.le_one q
  have e1 : (Measure.pi fun i : Fin 2 => Ber(1, 0, ![q0, q1] i)) {x : Fin 2 → ℕ | ∑ i, x i = 1}
      = Bin(2, q) {1} := h.measure_eq (measurableSet_singleton 1)
  have e2 : (Measure.pi fun i : Fin 2 => Ber(1, 0, ![q0, q1] i)) {x : Fin 2 → ℕ | ∑ i, x i = 2}
      = Bin(2, q) {2} := h.measure_eq (measurableSet_singleton 2)
  rw [BernoulliSum.measure_sum_one_two, binomial_singleton] at e1
  rw [BernoulliSum.measure_sum_two_two, binomial_singleton] at e2
  have hn1 : (0 : ℝ) ≤ ((q0 : I) : ℝ) * (1 - ((q1 : I) : ℝ))
      + ((q1 : I) : ℝ) * (1 - ((q0 : I) : ℝ)) :=
    add_nonneg (mul_nonneg (unitInterval.nonneg _) (sub_nonneg.2 (unitInterval.le_one _)))
      (mul_nonneg (unitInterval.nonneg _) (sub_nonneg.2 (unitInterval.le_one _)))
  have hn2 : (0 : ℝ) ≤ ((q0 : I) : ℝ) * ((q1 : I) : ℝ) :=
    mul_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _)
  have hn3 : (0 : ℝ) ≤ ((2 : ℕ).choose 1 : ℝ) * ((q : I) : ℝ) ^ 1 * (1 - ((q : I) : ℝ)) ^ (2 - 1) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 1))
      (pow_nonneg (sub_nonneg.2 hq1) _)
  have hn4 : (0 : ℝ) ≤ ((2 : ℕ).choose 2 : ℝ) * ((q : I) : ℝ) ^ 2 * (1 - ((q : I) : ℝ)) ^ (2 - 2) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _))
      (pow_nonneg (sub_nonneg.2 hq1) _)
  have t1 := congrArg ENNReal.toReal e1
  have t2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_ofReal hn1, ENNReal.toReal_ofReal hn3] at t1
  rw [ENNReal.toReal_ofReal hn2, ENNReal.toReal_ofReal hn4] at t2
  rw [h0, h1] at t1 t2
  norm_num at t1 t2
  nlinarith

end DECAYSTAT
