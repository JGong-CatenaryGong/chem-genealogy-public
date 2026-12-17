/-
ChemRelation — bridge vocabulary for the TH-000053 v3 ↔ TH-000216 v1 relation package.

LEFT  : TH-000053 v3  HFSCF  (Hartree–Fock Self-Consistent-Field Theory)
RIGHT : TH-000216 v1  SCI   (Selected-CI Second-Order Determinant Selection Criterion)

This file fixes the shared-model vocabulary used by the bridge:

* `RayleighHFDatum E` — a real inner product space `E`, a continuous linear operator
  `T : E →L[ℝ] E` (the CI Hamiltonian in the shared model) and a distinguished nonzero
  vector `hf` (the Hartree–Fock determinant).
* `rayleighHFRayleigh D` — the `HFSCF.HFRayleigh E` record obtained from a Rayleigh
  datum: energy = Rayleigh quotient `T.rayleighQuotient`, admissible states = nonzero
  vectors, exact energy = the full-space Rayleigh infimum, determinant class = `{hf}`.
* `ciLin M` / `ciOperator M` — the full-CI Hamiltonian of an `SCI.FullCIModel M`
  (reference block diagonal, reference–external block `coupling`, external block
  `diag` + `externalCoupling`) as a continuous linear operator on the real Euclidean
  coefficient space `EuclideanSpace ℝ (Ref ⊕ Ext)`.
* `modelSingleDatum` — the concrete `modelSingle` instance of `SCI` (Ref = Ext = Unit,
  $E_P = 0$, $H_{II} = -3$, coupling $= 2$) with the Hartree–Fock determinant equal to
  the reference vector `vecSingleRef = (1, 0)`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace ChemRelation

open HFSCF SCI

noncomputable section

/-! ## Rayleigh realization of the HF variational datum -/

/-- A Rayleigh datum: a real inner product space `E`, a continuous linear operator
`T : E →L[ℝ] E` (the CI Hamiltonian in the shared model) and a distinguished
nonzero vector `hf` (the Hartree–Fock determinant). -/
structure RayleighHFDatum (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  T : E →L[ℝ] E
  hf : E
  hf_ne_zero : hf ≠ 0

lemma rayleigh_bddBelow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) :
    BddBelow (Set.range fun x : {x : E // x ≠ 0} => T.rayleighQuotient (x : E)) :=
  ⟨-‖T‖, by
    rintro _ ⟨x, rfl⟩
    exact neg_le_of_abs_le (T.rayleighQuotient_le_norm (x : E))⟩

lemma rayleigh_bddBelow_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (S : Submodule ℝ E) :
    BddBelow (Set.range fun x : {x : S // x ≠ 0} => T.rayleighQuotient ((x : S) : E)) :=
  ⟨-‖T‖, by
    rintro _ ⟨x, rfl⟩
    exact neg_le_of_abs_le (T.rayleighQuotient_le_norm ((x : S) : E))⟩

/-- The `HFSCF.HFRayleigh` instance built from a Rayleigh datum: the variational energy
is the Rayleigh quotient `T.rayleighQuotient`, admissible trial states are the nonzero
vectors, the exact energy is the full-space Rayleigh infimum, and the determinant
class is the singleton `{hf}`. -/
def rayleighHFRayleigh {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : RayleighHFDatum E) : HFSCF.HFRayleigh E where
  energy := fun x => D.T.rayleighQuotient x
  admissible := fun x => x ≠ 0
  Eexact := ⨅ x : {x : E // x ≠ 0}, D.T.rayleighQuotient (x : E)
  exact_le := by
    intro s hs
    exact ciInf_le (rayleigh_bddBelow D.T) ⟨s, hs⟩
  IsDeterminant := fun x => x = D.hf
  det_admissible := by
    intro s hs
    rw [hs]
    exact D.hf_ne_zero
  hf := D.hf
  hf_isDet := rfl
  hf_optimal := by
    intro s hs
    rw [hs]

/-! ## Coordinate operator of a full-CI model -/

/-- Coordinate action of the full-CI Hamiltonian on `Ref ⊕ Ext → ℝ` (reference block
diagonal, reference–external block `coupling`, external block `diag` plus
`externalCoupling`). -/
def ciLin {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : SCI.FullCIModel Ref Ext) :
    (Ref ⊕ Ext → ℝ) →ₗ[ℝ] (Ref ⊕ Ext → ℝ) where
  toFun x := fun i =>
    match i with
    | Sum.inl P =>
        M.refEnergy P * x (Sum.inl P)
          + ∑ I : Ext, M.coupling I P * x (Sum.inr I)
    | Sum.inr I =>
        M.diag I * x (Sum.inr I)
          + ∑ P : Ref, M.coupling I P * x (Sum.inl P)
          + ∑ J : Ext, M.externalCoupling I J * x (Sum.inr J)
  map_add' x y := by
    funext i
    cases i with
    | inl P =>
        have hsum : (∑ I : Ext, M.coupling I P * (x (Sum.inr I) + y (Sum.inr I)))
            = (∑ I : Ext, M.coupling I P * x (Sum.inr I))
              + ∑ I : Ext, M.coupling I P * y (Sum.inr I) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun I _ => by ring)
        simp only [Pi.add_apply]
        rw [mul_add, hsum]
        ring
    | inr I =>
        have hP : (∑ P : Ref, M.coupling I P * (x (Sum.inl P) + y (Sum.inl P)))
            = (∑ P : Ref, M.coupling I P * x (Sum.inl P))
              + ∑ P : Ref, M.coupling I P * y (Sum.inl P) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun P _ => by ring)
        have hJ : (∑ J : Ext, M.externalCoupling I J * (x (Sum.inr J) + y (Sum.inr J)))
            = (∑ J : Ext, M.externalCoupling I J * x (Sum.inr J))
              + ∑ J : Ext, M.externalCoupling I J * y (Sum.inr J) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun J _ => by ring)
        simp only [Pi.add_apply]
        rw [mul_add, hP, hJ]
        ring
  map_smul' c x := by
    funext i
    cases i with
    | inl P =>
        have hsum : (∑ I : Ext, M.coupling I P * (c * x (Sum.inr I)))
            = ∑ I : Ext, c * (M.coupling I P * x (Sum.inr I)) :=
          Finset.sum_congr rfl (fun I _ => by ring)
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [hsum, mul_add, Finset.mul_sum]
        ring
    | inr I =>
        have hP : (∑ P : Ref, M.coupling I P * (c * x (Sum.inl P)))
            = ∑ P : Ref, c * (M.coupling I P * x (Sum.inl P)) :=
          Finset.sum_congr rfl (fun P _ => by ring)
        have hJ : (∑ J : Ext, M.externalCoupling I J * (c * x (Sum.inr J)))
            = ∑ J : Ext, c * (M.externalCoupling I J * x (Sum.inr J)) :=
          Finset.sum_congr rfl (fun J _ => by ring)
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [hP, hJ, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        ring

/-- The full-CI Hamiltonian of `M` as a continuous linear operator on the real
Euclidean coefficient space `EuclideanSpace ℝ (Ref ⊕ Ext)`. -/
def ciOperator {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : SCI.FullCIModel Ref Ext) :
    EuclideanSpace ℝ (Ref ⊕ Ext) →L[ℝ] EuclideanSpace ℝ (Ref ⊕ Ext) :=
  let e := EuclideanSpace.equiv (Ref ⊕ Ext) ℝ
  e.symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (ciLin M)).comp e.toContinuousLinearMap)

/-- The concrete `modelSingle` Rayleigh datum: the 2×2 model of `SCI.modelSingle`
on `EuclideanSpace ℝ (Unit ⊕ Unit)`, with the HF determinant equal to the reference
vector `vecSingleRef = (1, 0)`. -/
def modelSingleDatum : RayleighHFDatum (EuclideanSpace ℝ (Unit ⊕ Unit)) where
  T := ciOperator SCI.modelSingle
  hf := (EuclideanSpace.equiv (Unit ⊕ Unit) ℝ).symm SCI.vecSingleRef
  hf_ne_zero := by
    intro h
    have h' : SCI.vecSingleRef = 0 := by
      have := congrArg (EuclideanSpace.equiv (Unit ⊕ Unit) ℝ) h
      simpa using this
    have h1 := congrFun h' (Sum.inl ())
    simp [SCI.vecSingleRef] at h1

end

end ChemRelation