import Proofs.ESlater
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace EDEN
private def label {n : ℕ} (i : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (k : Fin n) := i.succAbove (σ k)

private theorem label_eq {n : ℕ} {i j : Fin (n+1)} {σ τ : Equiv.Perm (Fin n)} :
    label i σ = label j τ ↔ i = j ∧ σ = τ := by
  constructor
  · intro h
    have hij : i = j := by
      by_contra hn
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hn
      have hc := congrFun h (τ.symm k)
      exact Fin.succAbove_ne i (σ (τ.symm k)) (by simpa only [label, τ.apply_symm_apply, hk] using hc)
    subst j
    exact ⟨rfl, Equiv.ext fun k => Fin.succAbove_right_injective (congrFun h k)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private noncomputable def monomial {n : ℕ} {Y : Type*} (φ : Fin (n+1) → Y → ℂ)
    (f : Fin n → Fin (n+1)) (y : Fin n → Y) := ∏ k, φ (f k) (y k)

private theorem monomial_overlap {n : ℕ} {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [SigmaFinite μ] (φ : Fin (n+1) → Y → ℂ)
    (hint : ∀ i j, Integrable (fun y => conj (φ i y) * φ j y) μ)
    (hov : ∀ i j, (∫ y, conj (φ i y) * φ j y ∂μ) = if i = j then 1 else 0)
    (f g : Fin n → Fin (n+1)) :
    Integrable (fun y => conj (monomial φ f y) * monomial φ g y) (Measure.pi fun _ => μ) ∧
    (∫ y, conj (monomial φ f y) * monomial φ g y ∂(Measure.pi fun _ => μ)) =
      if f = g then 1 else 0 := by
  classical
  simp only [monomial, map_prod, ← Finset.prod_mul_distrib]
  constructor
  · exact Integrable.fintype_prod (μ := fun _ : Fin n => μ) (f := fun k z => conj (φ (f k) z) * φ (g k) z) (fun k => hint (f k) (g k))
  · rw [integral_fintype_prod_eq_prod (fun k z => conj (φ (f k) z) * φ (g k) z)]
    simp_rw [hov]
    by_cases h : f = g
    · simp [h]
    · obtain ⟨k,hk⟩ : ∃ k, f k ≠ g k := by simpa [funext_iff] using h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

private noncomputable def phase {n : ℕ} (i : Fin (n+1)) (σ : Equiv.Perm (Fin n)) : ℂ :=
  (-1)^i.val * ((Equiv.Perm.sign σ : ℤ) : ℂ)

private theorem phase_unit {n : ℕ} (i : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    conj (phase i σ) * phase i σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simp [phase,hs, ← mul_pow]

noncomputable def orbitalMatrix {n : ℕ} {Y : Type*} (φ : Fin (n+1) → Y → ℂ)
    (x : Y) (y : Fin n → Y) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun r i => φ i (Fin.cons (α := fun _ => Y) x y r)

private theorem signedMinor_expand {n : ℕ} {Y : Type*} (φ : Fin (n+1) → Y → ℂ)
    (x : Y) (y : Fin n → Y) (i : Fin (n+1)) :
    signedMinor (orbitalMatrix φ x y) i =
      ∑ σ : Equiv.Perm (Fin n), phase i σ * monomial φ (label i σ) y := by
  unfold signedMinor
  rw [← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp [phase, monomial, label, orbitalMatrix, Matrix.transpose_apply, Matrix.submatrix_apply, mul_assoc]

theorem slater_cofactor_gram {n : ℕ} {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [SigmaFinite μ] (φ : Fin (n+1) → Y → ℂ)
    (hint : ∀ i j, Integrable (fun y => conj (φ i y) * φ j y) μ)
    (hov : ∀ i j, (∫ y, conj (φ i y) * φ j y ∂μ) = if i = j then 1 else 0)
    (x : Y) (i j : Fin (n+1)) :
    Integrable (fun y => conj (signedMinor (orbitalMatrix φ x y) i) *
      signedMinor (orbitalMatrix φ x y) j) (Measure.pi fun _ => μ) ∧
    (∫ y, conj (signedMinor (orbitalMatrix φ x y) i) * signedMinor (orbitalMatrix φ x y) j
      ∂(Measure.pi fun _ => μ)) = if i = j then (n.factorial : ℂ) else 0 := by
  classical
  let term (σ τ : Equiv.Perm (Fin n)) (y : Fin n → Y) :=
    (conj (phase i σ) * phase j τ) *
    (conj (monomial φ (label i σ) y) * monomial φ (label j τ) y)
  have hsum (y : Fin n → Y) : conj (signedMinor (orbitalMatrix φ x y) i) *
      signedMinor (orbitalMatrix φ x y) j = ∑ σ, ∑ τ, term σ τ y := by
    simp only [signedMinor_expand, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by unfold term; ring
  have ht (σ τ : Equiv.Perm (Fin n)) : Integrable (term σ τ) (Measure.pi fun _ => μ) :=
    (monomial_overlap μ φ hint hov (label i σ) (label j τ)).1.const_mul _
  simp_rw [hsum]
  constructor
  · exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => ht σ τ
  · rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => ht σ τ))]
    simp_rw [integral_finsetSum _ (fun τ _ => ht _ τ)]
    simp only [term, integral_const_mul, (monomial_overlap μ φ hint hov _ _).2, label_eq]
    by_cases hij : i = j
    · subst j
      simp [mul_ite, phase_unit, Fintype.card_perm]
    · simp [hij]

theorem slater_density_from_orbitals {n : ℕ} {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [SigmaFinite μ] (φ : Fin (n+1) → Y → ℂ)
    (hint : ∀ i j, Integrable (fun y => conj (φ i y) * φ j y) μ)
    (hov : ∀ i j, (∫ y, conj (φ i y) * φ j y ∂μ) = if i = j then 1 else 0)
    (x : Y) :
    ((n + 1 : ℕ) : ℝ) * (∫ y, Complex.normSq (orbitalMatrix φ x y).det
      ∂(Measure.pi fun _ => μ)) / (n+1).factorial = ∑ i, Complex.normSq (φ i x) :=
  slater_occupied_density _ _ _ (fun _ _ => rfl)
    (fun i j => (slater_cofactor_gram μ φ hint hov x i j).1)
    (fun i j => (slater_cofactor_gram μ φ hint hov x i j).2)

theorem slater_spatial_density {n : ℕ} {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [SigmaFinite μ] {S : Type*} [Fintype S] (φ : Fin (n+1) → Y → ℂ)
    (hint : ∀ i j, Integrable (fun y => conj (φ i y) * φ j y) μ)
    (hov : ∀ i j, (∫ y, conj (φ i y) * φ j y ∂μ) = if i = j then 1 else 0)
    (xs : S → Y) :
    (∑ s, ((n+1 : ℕ) : ℝ) * (∫ y, Complex.normSq (orbitalMatrix φ (xs s) y).det
      ∂(Measure.pi fun _ => μ)) / (n+1).factorial) = ∑ i, ∑ s, Complex.normSq (φ i (xs s)) :=
  slater_spin_sum _ _ (fun s => slater_density_from_orbitals μ φ hint hov (xs s))

end EDEN


