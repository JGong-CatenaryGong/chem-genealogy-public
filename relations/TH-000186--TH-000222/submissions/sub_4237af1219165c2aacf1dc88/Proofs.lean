import Statements

/-!
# ChemRelation — proofs

Proofs of the primary `resultEquivalence` result `ChemRelation.Result` on the
commuting/diagonal canonical sector, of compatibility boundary theorems
(proposal-kernel distinguishability BP3, bead-number dependence outside the
commuting sector BP4, `P = 0` exclusion BP5), of the unit convention BP2, and of
non-vacuity witnesses.  Axiom policy: only `propext`, `Classical.choice`,
`Quot.sound`.
-/

open scoped BigOperators Matrix.Norms.Frobenius

namespace ChemRelation

noncomputable section

lemma spectralEnsemble_partitionFunction_eq {d : ℕ}
    (e : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) :
    (PIMD.spectralEnsemble e β hβ).partitionFunction =
      ∑ i : Fin (d + 1), Real.exp (-(β * e i)) := by
  simp [ChemLean.Kernel.DiscreteEnsemble.partitionFunction,
    ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight, PIMD.spectralEnsemble]

lemma bridgePremise_spectralChain {d : ℕ} (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β)
    (S : SymProposal (Fin (d + 1))) :
    bridgePremise (spectralChain t v β hβ S) t v β :=
  ⟨rfl, fun _ => rfl⟩

lemma conventionBridgePremise_holds {d : ℕ} (β : ℝ) (hβ : 0 < β) (t v : Fin (d + 1) → ℝ) :
    conventionBridgePremise β hβ t v := by
  intro i
  simp [ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight, PIMD.spectralEnsemble]

lemma partition_eq_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) (hB : bridgePremise M t v β) :
    M.partition = (PIMD.spectralEnsemble (fun i => t i + v i) β hβ).partitionFunction := by
  obtain ⟨hb, hE⟩ := hB
  rw [spectralEnsemble_partitionFunction_eq]
  change (∑ x, Real.exp (-(M.beta * M.energy x))) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [hb, hE i]

lemma pi_eq_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) (hB : bridgePremise M t v β)
    (i : Fin (d + 1)) :
    M.pi i = (PIMD.spectralEnsemble (fun i => t i + v i) β hβ).prob i := by
  obtain ⟨hb, hE⟩ := hB
  rw [M.pi_eq_weight_div i]
  unfold ChemLean.Kernel.DiscreteEnsemble.prob
  rw [partition_eq_of_bridge M t v β hβ ⟨hb, hE⟩]
  congr 1
  simp [Metropolis.Chain.weight, ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight,
    PIMD.spectralEnsemble, hb, hE i]

lemma weight_eq_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hB : bridgePremise M t v β)
    (i : Fin (d + 1)) :
    M.weight i = Real.exp (-(β * (t i + v i))) := by
  unfold Metropolis.Chain.weight
  rw [hB.1, hB.2 i]

lemma ringPartition_eq_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) (hB : bridgePremise M t v β)
    (P : ℕ) (hP : 0 < P) :
    (M.partition : ℂ) =
      PIMD.ringPartition (PIMD.diagonalHamiltonian (d + 1) t v) β P := by
  have hR := PIMD.ringPartition_diagonal_eq_discreteEnsemble d t v β hβ P hP
  have hM := partition_eq_of_bridge M t v β hβ hB
  rw [hR]
  exact congrArg Complex.ofReal hM

lemma quantumPartition_eq_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) (hB : bridgePremise M t v β) :
    (M.partition : ℂ) =
      PIMD.quantumPartition (PIMD.diagonalHamiltonian (d + 1) t v) β := by
  have hQ := PIMD.diagonal_quantumPartition_eq_discreteEnsemble d t v β hβ
  have hM := partition_eq_of_bridge M t v β hβ hB
  rw [hQ]
  exact congrArg Complex.ofReal hM

lemma pi_mul_ringPartition_eq {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) (hB : bridgePremise M t v β)
    (P : ℕ) (hP : 0 < P) (i : Fin (d + 1)) :
    (M.pi i : ℂ) * PIMD.ringPartition (PIMD.diagonalHamiltonian (d + 1) t v) β P =
      ((Real.exp (-(β * (t i + v i))) : ℝ) : ℂ) := by
  have hpi := M.pi_eq_weight_div i
  have hZ : M.pi i * M.partition = M.weight i := by
    rw [hpi]
    exact div_mul_cancel₀ _ M.partition_ne_zero
  have hZc : (M.pi i : ℂ) * (M.partition : ℂ) = (M.weight i : ℂ) := by
    exact_mod_cast hZ
  have hpart := ringPartition_eq_of_bridge M t v β hβ hB P hP
  have hw := weight_eq_of_bridge M t v β hB i
  rw [← hpart] at *
  rw [hZc, hw]

lemma equilibriumAverage_eq_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) (hB : bridgePremise M t v β)
    (A : Fin (d + 1) → ℝ) :
    M.equilibriumAverage A =
      ∑ i, (PIMD.spectralEnsemble (fun i => t i + v i) β hβ).prob i * A i := by
  rw [M.equilibriumAverage_eq_sum A]
  apply Finset.sum_congr rfl
  intro i _
  rw [pi_eq_of_bridge M t v β hβ hB i]

lemma hadamardS_inv : hadamardS⁻¹ = (1/2 : ℂ) • hadamardS := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma hadamardS_isUnit : IsUnit hadamardS := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  norm_num [Matrix.det_fin_two, hadamardS]

lemma hadamardS_conj_pauliZ : hadamardS * pauliZ * hadamardS⁻¹ = pauliX := by
  rw [hadamardS_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardS, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal,
      Matrix.vecHead, Matrix.vecTail] <;> norm_num

lemma heatOp_conj (U A : PIMD.Mat 2) (hU : IsUnit U) (τ : ℝ) :
    PIMD.heatOp (U * A * U⁻¹) τ = U * PIMD.heatOp A τ * U⁻¹ := by
  unfold PIMD.heatOp
  have hsmul : (-(τ : ℂ)) • (U * A * U⁻¹) = U * ((-(τ : ℂ)) • A) * U⁻¹ := by
    simp only [mul_smul_comm, smul_mul_assoc]
  rw [hsmul, Matrix.exp_conj U _ hU]

lemma heatOp_pauliZ' (τ : ℝ) :
    PIMD.heatOp pauliZ τ = !![(Real.exp (-τ) : ℂ), 0; 0, (Real.exp τ : ℂ)] := by
  rw [pauliZ, PIMD.heatOp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

lemma heatOp_pauliX' (τ : ℝ) :
    PIMD.heatOp pauliX τ =
      !![((Real.exp (-τ) + Real.exp τ) / 2 : ℂ),
         ((Real.exp (-τ) - Real.exp τ) / 2 : ℂ);
        ((Real.exp (-τ) - Real.exp τ) / 2 : ℂ),
        ((Real.exp (-τ) + Real.exp τ) / 2 : ℂ)] := by
  have hV : pauliX = hadamardS * pauliZ * hadamardS⁻¹ := hadamardS_conj_pauliZ.symm
  rw [hV, heatOp_conj hadamardS pauliZ hadamardS_isUnit τ, hadamardS_inv, heatOp_pauliZ']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardS, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma pauliZ_herm : pauliZ.IsHermitian := PIMD.isHermitian_diagonal_ofReal ![1, -1]

lemma pauliX_herm : pauliX.IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.conjTranspose_apply]

lemma Z1_re : (PIMD.ringPartition Hnc 1 1).re = (Real.exp (-1) + Real.exp 1)^2 / 2 := by
  have h1 := PIMD.ringPartition_eq_product_trace Hnc 1 1 (by norm_num)
  rw [show ((1 : ℝ) / ((1 : ℕ) : ℝ)) = (1 : ℝ) by norm_num] at h1
  rw [h1]
  change ((PIMD.heatOp pauliZ 1 * PIMD.heatOp pauliX 1) ^ 1).trace.re = _
  rw [heatOp_pauliZ', heatOp_pauliX', pow_one, Matrix.trace_fin_two]
  simp [-Complex.ofReal_exp, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma Z2_re : (PIMD.ringPartition Hnc 1 2).re =
    (Real.exp (-(1/2)) * Real.exp (1/2)^3 - Real.exp (-(1/2))^2 * Real.exp (1/2)^2 / 2 + Real.exp (-(1/2))^3 * Real.exp (1/2) + Real.exp (-(1/2))^4 / 4 + Real.exp (1/2)^4 / 4) := by
  have h2 := PIMD.ringPartition_eq_product_trace Hnc 1 2 (by norm_num)
  rw [show ((1 : ℝ) / ((2 : ℕ) : ℝ)) = (1/2 : ℝ) by norm_num] at h2
  rw [h2]
  change ((PIMD.heatOp pauliZ (1/2) * PIMD.heatOp pauliX (1/2)) ^ 2).trace.re = _
  rw [heatOp_pauliZ', heatOp_pauliX', pow_two, Matrix.trace_fin_two]
  simp [-Complex.ofReal_exp, Matrix.mul_apply, Fin.sum_univ_two]
  ring


theorem Z1_ne_Z2_nc : PIMD.ringPartition Hnc 1 1 ≠ PIMD.ringPartition Hnc 1 2 := by
  intro heq
  have hre := congrArg Complex.re heq
  rw [Z1_re, Z2_re] at hre
  set x := Real.exp (-(1/2 : ℝ)) with hx_def
  set y := Real.exp (1/2 : ℝ) with hy_def
  have hx : 0 < x := Real.exp_pos _
  have hy : (3/2 : ℝ) < y := by
    have h := Real.add_one_lt_exp (x := (1/2 : ℝ)) (by norm_num)
    linarith
  have hy0 : y ≠ 0 := ne_of_gt (lt_trans (by norm_num) hy)
  have ha : Real.exp (-1 : ℝ) = x^2 := by
    rw [hx_def, sq, ← Real.exp_add]; norm_num
  have hb : Real.exp (1 : ℝ) = y^2 := by
    rw [hy_def, sq, ← Real.exp_add]; norm_num
  rw [ha, hb] at hre
  have hxy0 : x * y = 1 := by
    rw [hx_def, hy_def, ← Real.exp_add]
    norm_num
  have hxy : x = y⁻¹ := by
    apply (mul_right_cancel₀ hy0)
    rw [hxy0, inv_mul_cancel₀ hy0]
  rw [hxy] at hre
  field_simp at hre
  ring_nf at hre
  have hpow : (y^2 - 1)^4 = 0 := by linear_combination (1/2 : ℝ) * hre
  have hy2 : y^2 - 1 = 0 := by by_contra hne; exact pow_ne_zero 4 hne hpow
  nlinarith [hy]


lemma ringPartition_zero {d : ℕ} (H : PIMD.SplitHamiltonian d) (β : ℝ) :
    PIMD.ringPartition H β 0 = (d : ℂ) := by
  unfold PIMD.ringPartition PIMD.trotterOp
  rw [pow_zero]
  simp [Matrix.trace]

lemma proposalBridge_refuted : ¬ proposalBridgePremise := by
  intro h
  have hAB : chainA4.P = chainB4.P :=
    h chainA4 chainB4 (fun _ => rfl) rfl
  have h01 := congrFun (congrFun hAB 0) 1
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have harg : -(chainA4.beta * (chainA4.energy 1 - chainA4.energy 0)) = (-1 : ℝ) := by
    norm_num [chainA4, witnessE4, mkChain]
  have haccA : chainA4.accept 0 1 = Real.exp (-1 : ℝ) := by
    unfold Metropolis.Chain.accept
    rw [harg, min_eq_right (le_of_lt hexp_lt)]
  have haccB : chainB4.accept 0 1 = Real.exp (-1 : ℝ) := haccA
  have hPA : chainA4.P 0 1 = Real.exp (-1 : ℝ) := by
    rw [Metropolis.Chain.P_of_ne chainA4 (by decide : (0 : Fin 4) ≠ 1), haccA]
    have hq : chainA4.q 0 1 = 1 := by
      norm_num [chainA4, pairSwapProposal4, mkChain]
    rw [hq, one_mul]
  have hPB : chainB4.P 0 1 = (1 / 3 : ℝ) * Real.exp (-1 : ℝ) := by
    rw [Metropolis.Chain.P_of_ne chainB4 (by decide : (0 : Fin 4) ≠ 1), haccB]
    have hq : chainB4.q 0 1 = (1 / 3 : ℝ) := by
      norm_num [chainB4, uniformProposal4, mkChain]
    rw [hq]
  rw [hPA, hPB] at h01
  have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  linarith

lemma chainA4_chainB4_same_pi_and_partition :
    chainA4.pi = chainB4.pi ∧ chainA4.partition = chainB4.partition := by
  have hZ : chainA4.partition = chainB4.partition := rfl
  refine ⟨funext (fun x => ?_), hZ⟩
  rw [chainA4.pi_eq_weight_div, chainB4.pi_eq_weight_div]
  have hw : chainA4.weight x = chainB4.weight x := rfl
  rw [hw, hZ]

lemma noncomm_Hnc : Hnc.T * Hnc.V ≠ Hnc.V * Hnc.T := by
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  norm_num [Hnc, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] at h01

lemma Z1_eq_Z2_diagonal (t v : Fin 2 → ℝ) :
    PIMD.ringPartition (PIMD.diagonalHamiltonian 2 t v) 1 1 =
      PIMD.ringPartition (PIMD.diagonalHamiltonian 2 t v) 1 2 := by
  rw [PIMD.ringPartition_diagonal_eq_quantum 2 t v 1 1 (by norm_num),
    PIMD.ringPartition_diagonal_eq_quantum 2 t v 1 2 (by norm_num)]

lemma beadIndependenceBridge_refuted : ¬ beadIndependenceBridgePremise := by
  intro h
  exact Z1_ne_Z2_nc (h Hnc)

lemma zeroBeadBridge_refuted : ¬ zeroBeadBridgePremise := by
  intro h
  have hz := h (fun _ => 0) (fun _ => 1) 1 one_pos swapProposal2
  have hMpart : (spectralChain (fun _ => 0) (fun _ => 1) 1 one_pos swapProposal2).partition =
      2 * Real.exp (-1 : ℝ) := by
    change (∑ i : Fin 2, Real.exp (-(1 * (0 + 1)))) = _
    rw [Fin.sum_univ_two]
    norm_num
    ring
  rw [hMpart, ringPartition_zero] at hz
  have hre := congrArg Complex.re hz
  rw [Complex.ofReal_re] at hre
  have hrhs : (((2 : ℕ) : ℂ)).re = (2 : ℝ) := by norm_num
  rw [hrhs] at hre
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

lemma ringPolymerPartition_eq_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) (hB : bridgePremise M t v β)
    (n : ℕ) :
    (M.partition : ℂ) =
      PIMD.ringPolymerPartition (PIMD.diagonalHamiltonian (d + 1) t v) β (n + 1) := by
  have hring := ringPartition_eq_of_bridge M t v β hβ hB (n + 1) (Nat.succ_pos n)
  have hpoly := PIMD.ringPartition_eq_ringPolymerPartition
    (PIMD.diagonalHamiltonian (d + 1) t v) β n
  exact hring.trans hpoly

lemma productTrace_eq_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) (hB : bridgePremise M t v β)
    (P : ℕ) (hP : 0 < P) :
    (M.partition : ℂ) =
      ((PIMD.heatOp (PIMD.diagonalHamiltonian (d + 1) t v).T (β / P) *
        PIMD.heatOp (PIMD.diagonalHamiltonian (d + 1) t v).V (β / P)) ^ P).trace := by
  have hring := ringPartition_eq_of_bridge M t v β hβ hB P hP
  have htr := PIMD.ringPartition_eq_product_trace
    (PIMD.diagonalHamiltonian (d + 1) t v) β P (Nat.ne_of_gt hP)
  exact hring.trans htr

lemma ensemble_partition_eq_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) (hB : bridgePremise M t v β) :
    M.ensemble.partitionFunction =
      (PIMD.spectralEnsemble (fun i => t i + v i) β hβ).partitionFunction := by
  rw [Metropolis.Chain.ensemble_partition_eq]
  exact partition_eq_of_bridge M t v β hβ hB

lemma acceptance_ratio_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hB : bridgePremise M t v β)
    (x y : Fin (d + 1)) :
    M.accept x y / M.accept y x =
      Real.exp (-(β * ((t y + v y) - (t x + v x)))) := by
  have hratio := Metropolis.Chain.acceptance_ratio M x y
  rw [hratio, hB.1, hB.2 y, hB.2 x]

lemma weight_mul_accept_comm_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (x y : Fin (d + 1)) :
    M.weight x * M.accept x y = M.weight y * M.accept y x :=
  Metropolis.Chain.weight_mul_accept_comm M x y

/-- Swapping kinetic and potential on the diagonal Hamiltonian leaves the Trotter
partition function equal to Left's mapped canonical partition function
(uses `PIMD.ringPartition_swap`). -/
lemma swap_ringPartition_eq_of_bridge {d : ℕ} (M : Metropolis.Chain (Fin (d + 1)))
    (t v : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) (hB : bridgePremise M t v β)
    (P : ℕ) (hP : 0 < P) :
    (M.partition : ℂ) =
      PIMD.ringPartition
        (⟨(PIMD.diagonalHamiltonian (d + 1) t v).V,
          (PIMD.diagonalHamiltonian (d + 1) t v).T,
          (PIMD.diagonalHamiltonian (d + 1) t v).hV,
          (PIMD.diagonalHamiltonian (d + 1) t v).hT⟩ : PIMD.SplitHamiltonian (d + 1))
        β P := by
  have hring := ringPartition_eq_of_bridge M t v β hβ hB P hP
  have hswap := PIMD.ringPartition_swap (PIMD.diagonalHamiltonian (d + 1) t v) β P
    (Nat.ne_of_gt hP)
  exact hring.trans hswap.symm

/-- **Primary relation theorem (`ChemRelation.Result`)**: `resultEquivalence` on the
commuting/diagonal canonical sector (`PIMD.diagonalHamiltonian`), with BP1
(`bridgePremise`) discharged by `spectralChain` and BP2 unit convention. -/
theorem Result : ResultStatement := by
  intro d t v β hβ P hP n S
  have hB := bridgePremise_spectralChain t v β hβ S
  have hMpart := partition_eq_of_bridge (spectralChain t v β hβ S) t v β hβ hB
  have hpart : ((spectralChain t v β hβ S).partition : ℂ) =
      PIMD.ringPartition (PIMD.diagonalHamiltonian (d + 1) t v) β P := by
    calc ((spectralChain t v β hβ S).partition : ℂ) =
          ((PIMD.spectralEnsemble (fun i => t i + v i) β hβ).partitionFunction : ℂ) :=
          congrArg Complex.ofReal hMpart
      _ = PIMD.quantumPartition (PIMD.diagonalHamiltonian (d + 1) t v) β :=
          (PIMD.diagonal_quantumPartition_eq_discreteEnsemble d t v β hβ).symm
      _ = PIMD.ringPartition (PIMD.diagonalHamiltonian (d + 1) t v) β P :=
          (PIMD.ringPartition_diagonal_eq_quantum (d + 1) t v β P hP).symm
  have hstat := Metropolis.metropolis_stationary (spectralChain t v β hβ S)
  have hcanon := Metropolis.metropolis_canonical (spectralChain t v β hβ S)
  have hdb := Metropolis.Chain.detailed_balance (spectralChain t v β hβ S)
  have hst := Metropolis.Chain.stationary_distribution (spectralChain t v β hβ S)
  refine ⟨hpart, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- quantumPartition via hZq and via ringPartition equality
    have hZq := PIMD.ringPartition_diagonal_eq_quantum (d + 1) t v β P hP
    exact hpart.trans hZq
  · exact ringPolymerPartition_eq_of_bridge (spectralChain t v β hβ S) t v β hβ hB n
  · exact productTrace_eq_of_bridge (spectralChain t v β hβ S) t v β hβ hB P hP
  · exact hMpart
  · exact ensemble_partition_eq_of_bridge (spectralChain t v β hβ S) t v β hβ hB
  · intro i
    exact pi_eq_of_bridge (spectralChain t v β hβ S) t v β hβ hB i
  · intro i
    exact pi_mul_ringPartition_eq (spectralChain t v β hβ S) t v β hβ hB P hP i
  · exact ⟨fun x y => hdb x y, fun y => hst y, hstat.2.2.1, hstat.2.2.2.1,
      hstat.2.2.2.2, hcanon.2.2.2.2.2⟩
  · intro A
    exact equilibriumAverage_eq_of_bridge (spectralChain t v β hβ S) t v β hβ hB A
  · intro x y
    exact acceptance_ratio_of_bridge (spectralChain t v β hβ S) t v β hB x y
  · intro x y
    exact weight_mul_accept_comm_of_bridge (spectralChain t v β hβ S) x y
  · intro M' hB'
    exact ringPartition_eq_of_bridge M' t v β hβ hB' P hP

lemma chainA4_P_01_ne_chainB4_P_01 : chainA4.P 0 1 ≠ chainB4.P 0 1 := by
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have harg : -(chainA4.beta * (chainA4.energy 1 - chainA4.energy 0)) = (-1 : ℝ) := by
    norm_num [chainA4, witnessE4, mkChain]
  have haccA : chainA4.accept 0 1 = Real.exp (-1 : ℝ) := by
    unfold Metropolis.Chain.accept
    rw [harg, min_eq_right (le_of_lt hexp_lt)]
  have haccB : chainB4.accept 0 1 = Real.exp (-1 : ℝ) := haccA
  have hPA : chainA4.P 0 1 = Real.exp (-1 : ℝ) := by
    rw [Metropolis.Chain.P_of_ne chainA4 (by decide : (0 : Fin 4) ≠ 1), haccA]
    have hq : chainA4.q 0 1 = 1 := by
      norm_num [chainA4, pairSwapProposal4, mkChain]
    rw [hq, one_mul]
  have hPB : chainB4.P 0 1 = (1 / 3 : ℝ) * Real.exp (-1 : ℝ) := by
    rw [Metropolis.Chain.P_of_ne chainB4 (by decide : (0 : Fin 4) ≠ 1), haccB]
    have hq : chainB4.q 0 1 = (1 / 3 : ℝ) := by
      norm_num [chainB4, uniformProposal4, mkChain]
    rw [hq]
  rw [hPA, hPB]
  intro heq
  linarith

lemma chainA4_P_ne_chainB4_P : chainA4.P ≠ chainB4.P :=
  fun h => chainA4_P_01_ne_chainB4_P_01 (congrFun (congrFun h 0) 1)

theorem proposalDistinguishability : ProposalDistinguishabilityStatement := by
  refine ⟨proposalBridge_refuted, chainA4_chainB4_same_pi_and_partition.1,
    chainA4_chainB4_same_pi_and_partition.2, chainA4_P_ne_chainB4_P,
    Metropolis.Chain.detailed_balance chainA4,
    Metropolis.Chain.stationary_distribution chainA4,
    Metropolis.Chain.detailed_balance chainB4,
    Metropolis.Chain.stationary_distribution chainB4⟩

theorem beadDependenceBoundary : BeadDependenceBoundaryStatement := by
  refine ⟨beadIndependenceBridge_refuted, noncomm_Hnc, Z1_eq_Z2_diagonal, ?_⟩
  intro M hpair
  exact Z1_ne_Z2_nc (hpair.1.symm.trans hpair.2)

theorem zeroBeadBoundary : ZeroBeadBoundaryStatement :=
  ⟨fun H β => ringPartition_zero H β, zeroBeadBridge_refuted⟩

theorem convention_holds : ConventionStatement := by
  intro d β hβ t v
  exact conventionBridgePremise_holds β hβ t v

theorem witness_instance : WitnessStatement := by
  have hR := Result (d := 3) (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos 2
    (by norm_num : (0 : ℕ) < 2) 1 pairSwapProposal4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (∑ i : Fin 4, Real.exp (-(1 * (0 + witnessE4 i)))) = _
    rw [Fin.sum_univ_four]
    have e0 : witnessE4 0 = 0 := by simp [witnessE4]
    have e1 : witnessE4 1 = 1 := by simp [witnessE4]
    have e2 : witnessE4 2 = 1 := by simp [witnessE4]
    have e3 : witnessE4 3 = 1 := by simp [witnessE4]
    rw [e0, e1, e2, e3]
    norm_num
    ring
  · apply Metropolis.Chain.pi_ne_of_energy_ne
      (spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4)
    have e0 : witnessE4 0 = 0 := by simp [witnessE4]
    have e1 : witnessE4 1 = 1 := by simp [witnessE4]
    change (0 : ℝ) + witnessE4 0 ≠ 0 + witnessE4 1
    rw [e0, e1]
    norm_num
  · have hsum := Metropolis.Chain.sum_pi_eq_one
      (spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4)
    rw [Fin.sum_univ_four] at hsum
    have h0 := (spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).pi_pos 0
    have h1 := (spectralChain (fun _ : Fin 4 => (0 : ℝ)) witnessE4 1 one_pos pairSwapProposal4).pi_pos 1
    exact ⟨h0, h1, by linarith⟩
  · exact hR.1
  · exact hR.2.1

end

end ChemRelation
