/-
  Relation artifact — statements and concrete witnesses.

  The main declaration `ChemRelation.Result` bundles the proved relation:

  * the left Gibbs entropy and the right thermodynamic entropy agree on the
    mapped canonical state (`entropy_agreement`);
  * both right-hand forms `k_B (ln Z + β U)` and `-k_B ∑ p log p` hold for that
    same number;
  * the left maximum-entropy bound applies to the canonical distribution.

  The file also contains the boundary/exclusion results (non-uniform canonical
  ensembles are strictly below the Boltzmann bound; non-canonical admissible
  distributions are strictly below the canonical entropy) and concrete
  non-empty witnesses on `Fin 2`.

  本文件陈述并见证上述关系：主声明 `ChemRelation.Result` 把已证明的关系打包，
  并给出 `Fin 2` 上的具体非空见证与边界/排除结论。
-/
import Proofs

open scoped BigOperators

namespace ChemRelation

/-! ## Main declaration -/

/-- **Main relation result.**  For every finite canonical ensemble `C` and every
positive Boltzmann constant `k_B`, the four statements hold simultaneously:

1. the left Gibbs entropy of the mapped probability equals the right
   thermodynamic entropy;
2. the right entropy has the card form `k_B (ln Z + β U)`;
3. the left entropy has the card form `-k_B ∑_i p_i log p_i`;
4. the left maximum-entropy bound `S_G ≤ k_B log Ω` applies.

    **主关系结论。** 对每个有限正则系综 `C` 与每个正 Boltzmann 常数 `k_B`，
    以下四条同时成立：映射概率的左侧 Gibbs 熵等于右侧热力学熵；右侧熵取
    理论卡形式 `k_B (ln Z + β U)`；左侧熵取理论卡形式
    `-k_B ∑_i p_i log p_i`；左侧最大熵界 `S_G ≤ k_B log Ω` 适用。-/
theorem Result {ι : Type*} [Fintype ι] (C : CANON.Ensemble ι) (kB : ℝ) (hkB : 0 < kB) :
    leftEntropy C kB = rightEntropy C kB ∧
      rightEntropy C kB =
        kB * (Real.log (C.partitionAt C.beta) + C.beta * C.meanEnergyAt C.beta) ∧
      Boltz.gibbsEntropy kB (C.probAt C.beta) =
        -kB * ∑ i : ι, C.probAt C.beta i * Real.log (C.probAt C.beta i) ∧
      leftEntropy C kB ≤ Boltz.boltzmannEntropy kB (Fintype.card ι) :=
  ⟨entropy_agreement C kB, rightEntropy_eq_log_add C kB,
    gibbsEntropy_eq_neg_sum kB (C.probAt C.beta), leftEntropy_le_boltzmann C hkB⟩

/-- The mapped form of the main result for a full bridge object.

    主结果在完整桥对象上的映射形式。-/
theorem ResultBridge {ι : Type*} [Fintype ι] (B : Bridge ι) :
    B.leftEntropyOf = B.rightEntropyOf ∧
      B.leftEntropyOf ≤ Boltz.boltzmannEntropy B.kB (Fintype.card ι) := by
  constructor
  · exact entropy_agreement B.ensemble B.kB
  · exact leftEntropy_le_boltzmann B.ensemble B.kB_pos

/-! ## Concrete finite-model witnesses -/

/-- Flat two-state ensemble: both energy levels are `0`, so the canonical
distribution is uniform at every inverse temperature.

    平坦二态系综：两个能级均为 `0`，故任意逆温度下正则分布都是均匀分布。-/
noncomputable def flatEnsemble : CANON.Ensemble (Fin 2) where
  energy := fun _ => 0
  beta := 1
  beta_pos := one_pos
  nonempty := ⟨0⟩

/-- Tilted two-state ensemble with energy levels `(0, -log 2)` at `β = 1`; its
canonical distribution is `(1/3, 2/3)`, not uniform.

    倾斜二态系综：能级 `(0, -log 2)`、`β = 1`；其正则分布为 `(1/3, 2/3)`，
    不是均匀分布。-/
noncomputable def tiltedEnsemble : CANON.Ensemble (Fin 2) where
  energy := ![0, -Real.log 2]
  beta := 1
  beta_pos := one_pos
  nonempty := ⟨0⟩

/-- The concrete bridge used as a non-empty witness: flat two-state ensemble,
`k_B = 1`. -/
noncomputable def flatBridge : Bridge (Fin 2) where
  ensemble := flatEnsemble
  kB := 1
  kB_pos := one_pos

theorem flat_partitionAt : flatEnsemble.partitionAt 1 = 2 := by
  unfold CANON.Ensemble.partitionAt flatEnsemble
  rw [Fin.sum_univ_two]
  norm_num

/-- The flat canonical distribution is exactly the left uniform distribution. -/
theorem flat_probAt_uniform : canonicalProb flatEnsemble = Boltz.uniformDist (Fin 2) :=
  probAt_eq_uniform_of_energy_const flatEnsemble 0 (fun _ => rfl) 1

/-- **Non-empty witness of the main relation.**  The concrete bridge
`flatBridge` satisfies both parts of `ResultBridge`, and its entropy value is
strictly positive (it equals `log 2`), so the relation is not vacuous.

    **主关系的非空见证。** 具体桥 `flatBridge` 同时满足 `ResultBridge` 的两部分，
    且其熵值严格为正（等于 `log 2`），故该关系并非空谈。-/
theorem witness_flatBridge :
    flatBridge.leftEntropyOf = flatBridge.rightEntropyOf ∧
      0 < flatBridge.leftEntropyOf := by
  refine ⟨entropy_agreement flatEnsemble 1, ?_⟩
  have h : flatBridge.leftEntropyOf =
      Boltz.boltzmannEntropy 1 (Fintype.card (Fin 2)) := by
    unfold Bridge.leftEntropyOf flatBridge leftEntropy
    rw [flat_probAt_uniform]
    exact Boltz.gibbsEntropy_uniform 1
  rw [h]
  unfold Boltz.boltzmannEntropy
  rw [Fintype.card_fin]
  norm_num
  exact Real.log_pos (by norm_num)

theorem tilted_partitionAt : tiltedEnsemble.partitionAt 1 = 3 := by
  unfold CANON.Ensemble.partitionAt
  rw [Fin.sum_univ_two]
  simp [tiltedEnsemble, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

/-- The tilted canonical probability at the first state is `1/3`. -/
theorem tilted_probAt_zero : tiltedEnsemble.probAt 1 0 = 1 / 3 := by
  unfold CANON.Ensemble.probAt
  rw [tilted_partitionAt]
  norm_num [tiltedEnsemble]

/-- The tilted canonical probability at the second state is `2/3`. -/
theorem tilted_probAt_one : tiltedEnsemble.probAt 1 1 = 2 / 3 := by
  unfold CANON.Ensemble.probAt
  rw [tilted_partitionAt]
  simp [tiltedEnsemble, Real.exp_log (by norm_num : (0:ℝ) < 2)]

/-- **Exclusion point: non-flat energies break the uniform coincidence.**  The
tilted canonical distribution is not the uniform distribution, so the exact
regime coincidence of `entropy_eq_boltzmann_of_energy_const` genuinely needs
constant energy levels.

    **排除点：非平坦能级破坏均匀重合。** 倾斜正则分布不是均匀分布，故
    `entropy_eq_boltzmann_of_energy_const` 的精确重合确实需要能级恒定。-/
theorem tilted_not_uniform : canonicalProb tiltedEnsemble ≠ Boltz.uniformDist (Fin 2) := by
  intro h
  have h0 : tiltedEnsemble.probAt 1 0 = Boltz.uniformDist (Fin 2) 0 := by
    have := congrFun h 0
    simpa [canonicalProb, tiltedEnsemble] using this
  rw [tilted_probAt_zero] at h0
  norm_num [Boltz.uniformDist, Fintype.card_fin] at h0

/-- **The left bound is strict for a non-uniform canonical state.**  For positive
`k_B` the tilted canonical state has Gibbs entropy strictly below `k_B log 2`,
so the bound `S_G ≤ k_B log Ω` is attained only at the uniform state, as proved
on the left.

    **非均匀正则状态的左侧界是严格的。** 对正 `k_B`，倾斜正则状态的 Gibbs 熵
    严格小于 `k_B log 2`，故界 `S_G ≤ k_B log Ω` 仅在均匀状态取到。-/
theorem tilted_entropy_lt_boltzmann {kB : ℝ} (hkB : 0 < kB) :
    leftEntropy tiltedEnsemble kB <
      Boltz.boltzmannEntropy kB (Fintype.card (Fin 2)) := by
  unfold leftEntropy canonicalProb
  refine Boltz.gibbsEntropy_lt_boltzmann hkB (tiltedEnsemble.probAt 1)
    (fun i => (tiltedEnsemble.probAt_pos 1 i).le) (tiltedEnsemble.sum_probAt 1) ?_
  refine ⟨0, ?_⟩
  rw [tilted_probAt_zero]
  unfold Boltz.stateCount
  rw [Fintype.card_fin]
  norm_num

/-- **Distinguishability witness.**  On the flat ensemble, `Boltz.twoState` is
admissible for the right maximum-entropy problem (same mean energy `0`) but is
not the canonical distribution; its left Gibbs entropy is strictly smaller than
the right thermodynamic entropy of the canonical state.  Thus the failure of
the bridge premise `p = p_canonical` is exactly what makes the two entropies
distinguishable.

    **可区分性见证。** 在平坦系综上，`Boltz.twoState` 满足右最大熵问题的约束
    （平均能量同为 `0`）但不是正则分布；其左侧 Gibbs 熵严格小于正则状态的右侧
    热力学熵。故桥前提 `p = p_正则` 失效正是两者可区分的原因。-/
theorem distinguish_flat_twoState {kB : ℝ} (hkB : 0 < kB) :
    Boltz.gibbsEntropy kB Boltz.twoState <
      Boltz.gibbsEntropy kB (flatEnsemble.probAt 1) := by
  apply strict_entropy_of_ne_canonical flatEnsemble hkB
  · intro i
    fin_cases i <;> norm_num [Boltz.twoState]
  · rw [Fin.sum_univ_two]
    norm_num [Boltz.twoState]
  · simp [CANON.Ensemble.meanEnergyAt, flatEnsemble]
  · intro h
    have hu : flatEnsemble.probAt 1 = Boltz.uniformDist (Fin 2) := flat_probAt_uniform
    have h0 : Boltz.twoState 0 = Boltz.uniformDist (Fin 2) 0 := by
      have := congrFun (h.trans hu) 0
      simpa using this
    norm_num [Boltz.twoState, Boltz.uniformDist, Fintype.card_fin] at h0

end ChemRelation
