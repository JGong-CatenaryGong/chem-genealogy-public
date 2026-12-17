import Statements

/-!
# ChemRelation — proofs

The proof composes two accepted endpoint results:

* `HMOSPEC.chain_hasEigenvector` and `HMOSPEC.chain_normalized` provide the
  normalized chain eigenpairs;
* `SCI.variational_selected_subspace_ge_ground` gives the full-space versus
  subspace Rayleigh–Ritz comparison on every real inner product space.

The only bridge is the transport of the chain operator to `EuclideanSpace`.
-/

noncomputable section

namespace ChemRelation

open HMOSPEC SCI
open scoped BigOperators

/-- Unit squared norm of every transported chain eigenmode. -/
theorem chainMode_norm (N : ℕ) (j : Fin N) :
    ‖chainMode (N := N) j‖ ^ 2 = 1 := by
  rw [chainMode, EuclideanSpace.real_norm_sq_eq]
  simpa using chain_normalized (N := N) j

/-- Eigenrelation of the transported chain operator. -/
lemma chainMode_eigen (α β : ℝ) {N : ℕ} (j : Fin N) :
    chainEuclidOp α β N (chainMode (N := N) j) =
      chainEnergy α β j • chainMode (N := N) j := by
  have heig := (chain_hasEigenvector (N := N) α β j).1
  rw [Module.End.mem_eigenspace_iff] at heig
  unfold chainMode
  rw [chainEuclidOp_toLp, heig]
  rfl

/-- The Rayleigh quotient of a transported chain eigenmode equals its Hückel
orbital energy. -/
theorem chainMode_rayleigh (N : ℕ) (α β : ℝ) (j : Fin N) :
    (chainEuclidOp α β N).rayleighQuotient (chainMode (N := N) j) =
      chainEnergy α β j := by
  rw [ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply, chainMode_eigen]
  simp [inner_smul_left, chainMode_norm N j]

/-- Rayleigh–Ritz comparison applied to a single Hückel trial mode. -/
theorem chainVariationalBound (n : ℕ) (α β : ℝ) (j : Fin (n + 1)) :
    (⨅ x : {x : EuclideanSpace ℝ (Fin (n + 1)) // x ≠ 0},
      (chainEuclidOp α β (n + 1)).rayleighQuotient
        (x : EuclideanSpace ℝ (Fin (n + 1))))
    ≤ chainEnergy α β j := by
  let N := n + 1
  let T := chainEuclidOp α β N
  let w := chainMode (N := N) j
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := chainModeSubspace (N := N) j
  have hw : w ≠ 0 := by
    intro h
    have h1 : ‖w‖ ^ 2 = 1 := chainMode_norm N j
    rw [h] at h1
    norm_num at h1
  have hS_ne : S ≠ ⊥ := by
    intro hbot
    have hmem : w ∈ S := Submodule.mem_span_singleton_self w
    rw [hbot] at hmem
    exact hw (by simpa using hmem)
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS_ne
  have hvar := SCI.variational_selected_subspace_ge_ground T S
  have hS_bdd : BddBelow (Set.range fun x : {x : S // x ≠ 0} =>
      T.rayleighQuotient ((x : S) : EuclideanSpace ℝ (Fin N))) := by
    refine ⟨-‖T‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact neg_le_of_abs_le (T.rayleighQuotient_le_norm ((x : S) : EuclideanSpace ℝ (Fin N)))
  have hwS : w ∈ S := Submodule.mem_span_singleton_self w
  let xw : {x : S // x ≠ 0} :=
    ⟨⟨w, hwS⟩, by intro h; apply hw; exact congrArg Subtype.val h⟩
  have hsub_le : (⨅ x : {x : S // x ≠ 0},
      T.rayleighQuotient ((x : S) : EuclideanSpace ℝ (Fin N)))
      ≤ T.rayleighQuotient w := by
    simpa using ciInf_le hS_bdd xw
  calc
    (⨅ x : {x : EuclideanSpace ℝ (Fin (n + 1)) // x ≠ 0},
      (chainEuclidOp α β (n + 1)).rayleighQuotient
        (x : EuclideanSpace ℝ (Fin (n + 1))))
        = (⨅ x : {x : EuclideanSpace ℝ (Fin N) // x ≠ 0},
            T.rayleighQuotient (x : EuclideanSpace ℝ (Fin N))) := rfl
    _ ≤ (⨅ x : {x : S // x ≠ 0},
          T.rayleighQuotient ((x : S) : EuclideanSpace ℝ (Fin N))) := hvar
    _ ≤ T.rayleighQuotient w := hsub_le
    _ = chainEnergy α β j := chainMode_rayleigh N α β j

/-- Optimize the single-mode bound over all open-chain Hückel modes. -/
theorem chainBestBound (n : ℕ) (α β : ℝ) :
    (⨅ x : {x : EuclideanSpace ℝ (Fin (n + 1)) // x ≠ 0},
      (chainEuclidOp α β (n + 1)).rayleighQuotient
        (x : EuclideanSpace ℝ (Fin (n + 1))))
    ≤ ⨅ j : Fin (n + 1), chainEnergy α β j := by
  apply le_ciInf
  intro j
  exact chainVariationalBound n α β j

/-- Composite relation result. -/
theorem Result : ResultStatement :=
  ⟨chainMode_norm, chainMode_rayleigh, chainVariationalBound, chainBestBound⟩

/-- Concrete two-site witness at `α=0, β=1`: both modes are nonzero, their
Rayleigh values are `1` and `-1`, and the full-space infimum is at most `-1`,
hence strictly below the excited-mode trial value `1`. -/
theorem witness : witnessStatement := by
  have h0ne : chainMode (N := 2) (0 : Fin 2) ≠ 0 := by
    intro h
    have h1 : ‖chainMode (N := 2) (0 : Fin 2)‖ ^ 2 = 1 := chainMode_norm 2 0
    rw [h] at h1
    norm_num at h1
  have h1ne : chainMode (N := 2) (1 : Fin 2) ≠ 0 := by
    intro h
    have h1 : ‖chainMode (N := 2) (1 : Fin 2)‖ ^ 2 = 1 := chainMode_norm 2 1
    rw [h] at h1
    norm_num at h1
  have hE0 : chainEnergy 0 1 (0 : Fin 2) = 1 := by
    unfold chainEnergy chainAngle
    norm_num [Real.cos_pi_div_three]
  have hE1 : chainEnergy 0 1 (1 : Fin 2) = -1 := by
    unfold chainEnergy chainAngle
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    norm_num [hcos]
  have hbound : (⨅ x : {x : EuclideanSpace ℝ (Fin 2) // x ≠ 0},
      (chainEuclidOp 0 1 2).rayleighQuotient x) ≤ -1 := by
    have h := chainVariationalBound 1 0 1 (1 : Fin 2)
    simpa [hE1] using h
  have hstrict : (⨅ x : {x : EuclideanSpace ℝ (Fin 2) // x ≠ 0},
      (chainEuclidOp 0 1 2).rayleighQuotient x) < 1 := by
    linarith
  exact ⟨h0ne, h1ne, hE0, hE1, hbound, hstrict⟩

end ChemRelation
