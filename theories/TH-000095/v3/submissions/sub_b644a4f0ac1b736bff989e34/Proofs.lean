/-
TH-000095 (G2) — 汇总主定理、锐性检查与非平凡性检验 /
Assembled main theorems, sharpness checks and nontriviality tests.

* `G2.photon_statistics_distinguish_states` — 卡片前三款：相干态 $g^{(2)}(0)=1$、热态
  $g^{(2)}(0)=2$、Fock 态 $g^{(2)}(0)=1-1/n\ge0$，故光子数矩区分三族态。
  The first three clauses of the card: the coherent, thermal and Fock values of
  $g^{(2)}(0)$, which is what lets the moments distinguish the three families.
* `G2.classical_bound_excludes_antibunching` — 卡片第四、五款：经典非负光强混合满足
  $g^{(2)}(0)\ge1$，因此 $g^{(2)}(0)<1$ 排除任何经典实现。
  The fourth and fifth clauses: every classical nonnegative-intensity mixture satisfies
  $g^{(2)}(0)\ge1$, so $g^{(2)}(0)<1$ excludes any classical realization.
* `G2.detector_loss_preserves_classicality` — 卡片末款：透射率 $\eta>0$ 的探测损耗不改变
  经典 $g^{(2)}(0)$，衰减后的经典场仍满足 $g^{(2)}(0)\ge1$。
  The last clause: detector loss with transmissivity $\eta>0$ leaves the classical
  $g^{(2)}(0)$ invariant, so an attenuated classical field still has $g^{(2)}(0)\ge1$.
* 锐性与非平凡性 / sharpness and nontriviality: 单分量混合给出 $g^{(2)}(0)=1$、两分量
  等权混合给出 $g^{(2)}(0)=2$、任意 $A>1$ 都可由经典混合实现（故下界 $1$ 不可再降低）、
  以及 $n=2$ 的 Fock 态确实不能被经典混合复现。
  A single-component mixture gives $g^{(2)}(0)=1$, an equal two-component mixture gives
  $g^{(2)}(0)=2$, every $A>1$ is attained classically (so the bound $1$ cannot be lowered),
  and the $n=2$ Fock state is genuinely not classically reproducible.
-/
import Statements

open scoped BigOperators

namespace G2

/-! ### 主定理 1：三族态的二阶相干度 / Main theorem 1: the three families -/

/-- 卡片前三款合并：对任意 $\bar n_x,\bar n_y>0$ 与整数 $n\ge1$，
$\bar n_x$ 的相干态 $g^{(2)}(0)=1$，$\bar n_y$ 的热态 $g^{(2)}(0)=2$，
$n$ 光子 Fock 态 $g^{(2)}(0)=1-1/n$ 且非负。
The first three clauses combined. -/
theorem photon_statistics_distinguish_states (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (k : ℕ) (hk : 1 ≤ k) :
    ((coherentState x hx).g2 (coherent_mean_pos x hx) = 1) ∧
    ((thermalState y hy).g2 (thermal_mean_pos y hy) = 2) ∧
    ((fockState k).g2 (fock_mean_pos k hk) = 1 - 1 / (k : ℝ)) ∧
    (0 ≤ (fockState k).g2 (fock_mean_pos k hk)) :=
  ⟨coherent_g2 x hx, thermal_g2 y hy, fock_g2 k hk, fock_g2_nonneg k hk⟩

/-! ### 主定理 2：经典下界与非经典性判据 / Main theorem 2: classical bound and criterion -/

/-- 卡片第四、五款合并：任意非负光强经典混合满足 $0\le g^{(2)}(0)$ 与
$1\le g^{(2)}(0)$；并且只要某个态的矩满足 $g^{(2)}(0)<1$，就不存在复现其
$\langle n\rangle$ 与 $\langle n(n-1)\rangle$ 的经典混合。
The fourth and fifth clauses combined: every classical nonnegative-intensity mixture
satisfies $0\le g^{(2)}(0)$ and $1\le g^{(2)}(0)$; and no classical mixture reproduces the
first two moments of any state whose $g^{(2)}(0)<1$. -/
theorem classical_bound_excludes_antibunching :
    (∀ {ι : Type*} [Fintype ι] (C : ClassicalMixture ι), 0 < C.mean → 1 ≤ C.g2) ∧
    (∀ {ι : Type*} [Fintype ι] (C : ClassicalMixture ι), 0 < C.mean → 0 ≤ C.g2) ∧
    (∀ (M : PhotonMoments), M.g2 < 1 →
      ∀ {ι : Type*} [Fintype ι] (C : ClassicalMixture ι),
        C.mean = M.mean → C.secondMoment = M.factorialSecond → False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ C hC
    exact classical_g2_ge_one C hC
  · intro ι _ C _
    exact classical_g2_nonneg C
  · intro M hlt ι _ C hm hs
    exact g2_lt_one_excludes_classical M hlt C hm hs

/-! ### 主定理 3：探测损耗 / Main theorem 3: detector loss -/

/-- 卡片末款：透射率 $\eta>0$ 的探测损耗把 $I_i$ 变为 $\eta I_i$，经典 $g^{(2)}(0)$ 不变，
故衰减后的经典场仍满足 $g^{(2)}(0)\ge1$：损耗不会把经典场变成反聚束量子态。
The last clause: detector loss with transmissivity $\eta>0$ maps $I_i\mapsto\eta I_i$,
leaves the classical $g^{(2)}(0)$ invariant, and an attenuated classical field still has
$g^{(2)}(0)\ge1$; loss does not turn a classical field into an antibunched state. -/
theorem detector_loss_preserves_classicality {ι : Type*} [Fintype ι] (C : ClassicalMixture ι)
    (η : ℝ) (hη : 0 < η) (hmean : 0 < C.mean) :
    ((C.attenuate η hη.le).g2 = C.g2) ∧ (1 ≤ (C.attenuate η hη.le).g2) :=
  ⟨classical_g2_attenuate C η hη hmean, classical_g2_attenuate_ge_one C η hη hmean⟩

/-! ### 非平凡性检验 / Nontriviality tests -/

/-- 两分量等权经典混合：光强 $0$ 与 $2\bar n$，各占一半权重。
An equal-weight two-component classical mixture with intensities $0$ and $2\bar n$. -/
noncomputable def twoLevelMixture (x : ℝ) (hx : 0 ≤ x) : ClassicalMixture (Fin 2) where
  weight := fun _ => 1 / 2
  intensity := fun i => if i = 0 then 0 else 2 * x
  weight_nonneg := fun _ => by norm_num
  weight_sum := by
    rw [Fin.sum_univ_two]
    norm_num
  intensity_nonneg := by
    intro i
    split_ifs with h
    · norm_num
    · linarith

/-- 两分量混合的平均光强为 $\bar n$ / its mean intensity. -/
theorem twoLevelMixture_mean (x : ℝ) (hx : 0 ≤ x) : (twoLevelMixture x hx).mean = x := by
  unfold ClassicalMixture.mean twoLevelMixture
  rw [Fin.sum_univ_two]
  norm_num
  ring

/-- 两分量混合的二阶光强矩为 $2\bar n^{2}$ / its second intensity moment. -/
theorem twoLevelMixture_secondMoment (x : ℝ) (hx : 0 ≤ x) :
    (twoLevelMixture x hx).secondMoment = 2 * x ^ 2 := by
  unfold ClassicalMixture.secondMoment twoLevelMixture
  rw [Fin.sum_univ_two]
  norm_num
  ring

/-- 两分量等权混合给出 $g^{(2)}(0)=2$：热态的 $g^{(2)}(0)$ 因此可由经典混合实现，
不构成非经典性证据。The equal two-component mixture has $g^{(2)}(0)=2$, so the thermal
value is classically attainable and is not evidence of nonclassicality. -/
theorem twoLevelMixture_g2 (x : ℝ) (hx : 0 < x) : (twoLevelMixture x hx.le).g2 = 2 := by
  unfold ClassicalMixture.g2
  rw [twoLevelMixture_mean x hx.le, twoLevelMixture_secondMoment x hx.le]
  have hx0 : x ≠ 0 := ne_of_gt hx
  field_simp

/-- 单分量经典混合（单个相干场）：光强 $I$、权重 $1$。
A single-component classical mixture: one coherent field of intensity $I$. -/
noncomputable def singleIntensityMixture (I : ℝ) (hI : 0 ≤ I) : ClassicalMixture PUnit where
  weight := fun _ => 1
  intensity := fun _ => I
  weight_nonneg := fun _ => zero_le_one
  weight_sum := by simp
  intensity_nonneg := fun _ => hI

/-- 单分量混合给出 $g^{(2)}(0)=1$，即经典下界本身被相干场取到。
A single-component mixture has $g^{(2)}(0)=1$: the classical lower bound itself is
attained by a coherent field. -/
theorem singleIntensityMixture_g2 (I : ℝ) (hI : 0 < I) :
    (singleIntensityMixture I hI.le).g2 = 1 := by
  unfold ClassicalMixture.g2 ClassicalMixture.mean ClassicalMixture.secondMoment
    singleIntensityMixture
  have hI0 : I ≠ 0 := ne_of_gt hI
  simp only [mul_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
  exact div_self (pow_ne_zero 2 hI0)

/-- 相干态的 $g^{(2)}(0)$ 与同平均光强的单分量经典混合完全一致：$1$ 是经典参考水平。
The coherent state's $g^{(2)}(0)$ coincides with that of the single-component classical
mixture of the same mean intensity: $1$ is the classical reference level. -/
theorem coherent_matches_classical (x : ℝ) (hx : 0 < x) :
    (coherentState x hx).g2 (coherent_mean_pos x hx) = (singleIntensityMixture x hx.le).g2 := by
  rw [coherent_g2 x hx, singleIntensityMixture_g2 x hx]

/-- 热态的 $g^{(2)}(0)$ 与两分量等权经典混合一致：$2$ 也是经典可实现的。
The thermal $g^{(2)}(0)$ coincides with that of the equal two-component classical mixture:
$2$ is classically attainable as well. -/
theorem thermal_matches_classical (y : ℝ) (hy : 0 < y) :
    (thermalState y hy).g2 (thermal_mean_pos y hy) = (twoLevelMixture (y / 2) (by linarith)).g2 := by
  rw [thermal_g2 y hy, twoLevelMixture_g2 (y / 2) (by linarith)]

/-- 锐性：任意 $A>1$ 都是某个经典混合的 $g^{(2)}(0)$，故经典下界 $1$ 不能降低。
Sharpness: every $A>1$ is the $g^{(2)}(0)$ of some classical mixture, so the classical
bound $1$ cannot be lowered. -/
noncomputable def sharpMixture (A : ℝ) (hA : 1 ≤ A) : ClassicalMixture (Fin 2) where
  weight := fun i => if i = 0 then 1 - A⁻¹ else A⁻¹
  intensity := fun i => if i = 0 then 0 else 1
  weight_nonneg := by
    intro i
    split_ifs with h
    · have hA0 : (0 : ℝ) < A := by linarith
      have : A⁻¹ ≤ 1 := by
        rw [inv_le_one₀ hA0]
        exact hA
      linarith
    · have hA0 : (0 : ℝ) < A := by linarith
      positivity
  weight_sum := by
    rw [Fin.sum_univ_two]
    norm_num
  intensity_nonneg := by
    intro i
    split_ifs <;> norm_num

/-- 锐性定理：$g^{(2)}(0)=A$ 对任意 $A>1$ 可由经典混合实现。
The sharpness theorem: $g^{(2)}(0)=A$ is classically realizable for every $A>1$. -/
theorem sharpMixture_g2 (A : ℝ) (hA : 1 < A) : (sharpMixture A hA.le).g2 = A := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hAinv : A⁻¹ ≠ 0 := by positivity
  unfold ClassicalMixture.g2 ClassicalMixture.mean ClassicalMixture.secondMoment sharpMixture
  rw [Fin.sum_univ_two]
  norm_num
  field_simp

/-- $n=2$ 的 Fock 态给出 $g^{(2)}(0)=1/2$ / the two-photon Fock state has $g^{(2)}(0)=1/2$. -/
theorem fock_two_g2 : (fockState 2).g2 (fock_mean_pos 2 (by norm_num)) = 1 / 2 := by
  rw [fock_g2 2 (by norm_num)]
  norm_num

/-- $n=2$ 的 Fock 态不能被任何经典光强混合复现（其矩满足 $g^{(2)}(0)=1/2<1$）。
The two-photon Fock state is not reproducible by any classical intensity mixture. -/
theorem fock_two_not_classical {ι : Type*} [Fintype ι] (C : ClassicalMixture ι)
    (hm : C.mean = (fockState 2).mean)
    (hs : C.secondMoment = (fockState 2).factorialSecond) : False := by
  have hpos : 0 < (fockState 2).mean := fock_mean_pos 2 (by norm_num)
  have hlt : ((fockState 2).toMoments hpos).g2 < 1 := by
    have h := fock_g2_lt_one 2 (by norm_num)
    simpa [PhotonNumberDistribution.toMoments, PhotonNumberDistribution.g2] using h
  exact g2_lt_one_excludes_classical _ hlt C hm hs

/-- 损耗的具体检验：透射率 $\eta=1/2$ 的两分量混合 $g^{(2)}(0)$ 仍为 $2$。
A concrete loss check: the two-component mixture attenuated at $\eta=1/2$ still has
$g^{(2)}(0)=2$. -/
theorem nontrivial_attenuated_twoLevel (x : ℝ) (hx : 0 < x) :
    ((twoLevelMixture x hx.le).attenuate (1 / 2) (by norm_num)).g2 = 2 := by
  have hmean : 0 < (twoLevelMixture x hx.le).mean := by
    rw [twoLevelMixture_mean x hx.le]
    exact hx
  rw [classical_g2_attenuate (twoLevelMixture x hx.le) (1 / 2) (by norm_num) hmean]
  exact twoLevelMixture_g2 x hx

/-- 锐性的具体求值：$A=3$ 的经典混合确实给出 $g^{(2)}(0)=3$。
A concrete sharpness evaluation: the classical mixture for $A=3$ has
$g^{(2)}(0)=3$. -/
theorem sharpMixture_three : (sharpMixture 3 (by norm_num)).g2 = 3 :=
  sharpMixture_g2 3 (by norm_num)

end G2


