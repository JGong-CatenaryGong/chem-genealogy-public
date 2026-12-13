import Definitions

/-!
# Molecular point groups and irreducible-representation orthogonality

Core finite-complex-group statements for a fixed molecular nuclear framework:
the group average of any matrix over an irreducible unitary representation is a
scalar matrix (Schur averaging), together with the intertwining, Schur-lemma and
trace identities that drive the great orthogonality theorem.
-/


namespace PointGroup
open Matrix
variable {G : Type} [Group G] [Fintype G]

theorem avgOp_intertwines {d e : ℕ}
    {ρ : MatrixRep G d} {σ : MatrixRep G e}
    (hρ : IsUnitaryRep ρ) (hσ : IsUnitaryRep σ) (A : Matrix (Fin e) (Fin d) ℂ) (h : G) :
    σ h * avgOp ρ σ A = avgOp ρ σ A * ρ h := by
  have hL : ∀ g : G, σ h * (σ g * A * star (ρ g)) = σ (h * g) * A * star (ρ g) := by
    intro g
    conv_lhs => rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [← map_mul]
  have h1 : σ h * avgOp ρ σ A = ∑ g : G, σ (h * g) * A * star (ρ g) := by
    rw [avgOp, Matrix.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => hL g)
  have h2 : (∑ g : G, σ (h * g) * A * star (ρ g))
      = ∑ g : G, σ g * A * star (ρ (h⁻¹ * g)) := by
    refine Finset.sum_bij (fun a _ => h * a) ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ hh; exact mul_left_cancel hh
    · intro b _; exact ⟨h⁻¹ * b, Finset.mem_univ _, by rw [mul_inv_cancel_left]⟩
    · intro a _; rw [inv_mul_cancel_left]
  have h3 : ∀ g : G, σ g * A * star (ρ (h⁻¹ * g)) = σ g * A * ρ (g⁻¹ * h) := by
    intro g
    have hstar : star (ρ (h⁻¹ * g)) = ρ (g⁻¹ * h) := by
      rw [star_eq_inv hρ, _root_.mul_inv_rev, inv_inv]
    rw [hstar]
  have h4 : ∀ g : G, (σ g * A * star (ρ g)) * ρ h = σ g * A * ρ (g⁻¹ * h) := by
    intro g
    conv_lhs => rw [Matrix.mul_assoc]
    rw [star_eq_inv hρ, ← map_mul]
  have h5 : avgOp ρ σ A * ρ h = ∑ g : G, σ g * A * ρ (g⁻¹ * h) := by
    rw [avgOp, Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun g _ => h4 g)
  calc σ h * avgOp ρ σ A
      = ∑ g : G, σ (h * g) * A * star (ρ g) := h1
    _ = ∑ g : G, σ g * A * star (ρ (h⁻¹ * g)) := h2
    _ = ∑ g : G, σ g * A * ρ (g⁻¹ * h) := Finset.sum_congr rfl (fun g _ => h3 g)
    _ = avgOp ρ σ A * ρ h := h5.symm

theorem avgOp_trace {d : ℕ} {ρ : MatrixRep G d} (hunit : IsUnitaryRep ρ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (avgOp ρ ρ A).trace = (Nat.card G : ℂ) * A.trace := by
  have hterm : ∀ g : G, (ρ g * A * star (ρ g)).trace = A.trace := by
    intro g
    have h1 : star (ρ g) * ρ g = 1 := (mul_eq_one_comm (M := Matrix (Fin d) (Fin d) ℂ)).mp (hunit g)
    calc (ρ g * A * star (ρ g)).trace = (star (ρ g) * (ρ g * A)).trace := by
          rw [Matrix.trace_mul_comm (ρ g * A) (star (ρ g))]
      _ = ((star (ρ g) * ρ g) * A).trace := by rw [Matrix.mul_assoc]
      _ = (1 * A).trace := by rw [h1]
      _ = A.trace := by rw [one_mul]
  rw [avgOp, Matrix.trace_sum]
  rw [Finset.sum_congr rfl (fun g _ => hterm g), Finset.sum_const, Finset.card_univ]
  rw [Nat.card_eq_fintype_card, nsmul_eq_mul]

theorem intertwiner_zero_or_bijective {d e : ℕ} {ρ : MatrixRep G d} {σ : MatrixRep G e}
    (hρ : IsIrreducible ρ) (hσ : IsIrreducible σ) (T : Matrix (Fin e) (Fin d) ℂ)
    (hT : ∀ g : G, σ g * T = T * ρ g) :
    T = 0 ∨ Function.Bijective (Matrix.toLin' T) := by
  have hker : IsInvariantSubspace ρ (LinearMap.ker (Matrix.toLin' T)) := by
    intro g v hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
    calc T *ᵥ (ρ g *ᵥ v) = (T * ρ g) *ᵥ v := Matrix.mulVec_mulVec v T (ρ g)
      _ = (σ g * T) *ᵥ v := by rw [hT g]
      _ = σ g *ᵥ (T *ᵥ v) := (Matrix.mulVec_mulVec v (σ g) T).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  rcases hρ.2 _ hker with hbot | htop
  · have hinj : Function.Injective (Matrix.toLin' T) := by
      rwa [← LinearMap.ker_eq_bot]
    have hrange : IsInvariantSubspace σ (LinearMap.range (Matrix.toLin' T)) := by
      intro g w hw
      obtain ⟨v, hv⟩ := hw
      refine ⟨ρ g *ᵥ v, ?_⟩
      rw [← hv, Matrix.toLin'_apply, Matrix.toLin'_apply]
      calc T *ᵥ (ρ g *ᵥ v) = (T * ρ g) *ᵥ v := Matrix.mulVec_mulVec v T (ρ g)
        _ = (σ g * T) *ᵥ v := by rw [hT g]
        _ = σ g *ᵥ (T *ᵥ v) := (Matrix.mulVec_mulVec v (σ g) T).symm
    rcases hσ.2 _ hrange with hbot2 | htop2
    · left
      have hf0 : Matrix.toLin' T = 0 := (LinearMap.range_eq_bot).mp hbot2
      exact (Matrix.toLin' (R := ℂ) (m := Fin e) (n := Fin d)).map_eq_zero_iff.mp hf0
    · right
      exact ⟨hinj, (LinearMap.range_eq_top).mp htop2⟩
  · left
    have hf0 : Matrix.toLin' T = 0 := (LinearMap.ker_eq_top).mp htop
    exact (Matrix.toLin' (R := ℂ) (m := Fin e) (n := Fin d)).map_eq_zero_iff.mp hf0

theorem avgOp_self_eq_smul_one {d : ℕ} {ρ : MatrixRep G d} (hρ : IsIrreducible ρ)
    (hunit : IsUnitaryRep ρ) (A : Matrix (Fin d) (Fin d) ℂ) :
    avgOp ρ ρ A = ((Nat.card G : ℂ) * A.trace / (d : ℂ)) • 1 := by
  have hd : (d : ℂ) ≠ 0 := by
    have hne : d ≠ 0 := by
      rintro rfl
      haveI : Subsingleton (Fin 0 → ℂ) := ⟨fun f g => funext fun x => x.elim0⟩
      exact (not_subsingleton_iff_nontrivial.mpr hρ.1) inferInstance
    exact Nat.cast_ne_zero.mpr hne
  obtain ⟨c, hc⟩ : ∃ c : ℂ, avgOp ρ ρ A = c • 1 := by
    haveI hnt : Nontrivial (Fin d → ℂ) := hρ.1
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (avgOp ρ ρ A))
    have hTw : ∀ g : G, ρ g * (avgOp ρ ρ A - μ • 1) = (avgOp ρ ρ A - μ • 1) * ρ g := by
      intro g
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.one_mul, avgOp_intertwines hunit hunit A g]
    have hnotInj : ¬ Function.Injective (Matrix.toLin' (avgOp ρ ρ A - μ • 1)) := by
      intro hinj
      rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] at hμ
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
      rw [LinearMap.mem_ker] at hv_mem
      have h2 : (Matrix.toLin' (avgOp ρ ρ A - μ • 1)) v = 0 := by
        rw [map_sub, LinearEquiv.map_smul, Matrix.toLin'_one]
        simpa using hv_mem
      have h3 : v = 0 := hinj (a₁ := v) (a₂ := 0) (by rw [h2, map_zero])
      exact hv_ne h3
    rcases intertwiner_zero_or_bijective hρ hρ (avgOp ρ ρ A - μ • 1) hTw with hzero | hbij
    · exact ⟨μ, sub_eq_zero.mp hzero⟩
    · exact absurd hbij.1 hnotInj
  have htr := avgOp_trace hunit A
  rw [hc] at htr
  rw [Matrix.trace_smul, Matrix.trace_one] at htr
  simp only [Fintype.card_fin, smul_eq_mul] at htr
  rw [hc]
  congr 1
  rw [eq_div_iff hd]
  exact htr

end PointGroup
