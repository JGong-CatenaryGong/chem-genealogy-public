/-
  Accepted interface copy (declaration names and signatures verbatim).
  theory_no: TH-000071
  version: 3
  submission_id: sub_54119ab407eec6c9e2c55080
  repo_commit: 6b3a7712f05a40e26c1536672f2d45c6e67bf79d

  Source: accepted formalization of "Electron Density and the Electrostatic (Feynman) Theorem".  Import lines removed and the
  source files concatenated in dependency order, so the union compiles as one
  module.  Declaration names and signatures are unchanged.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi

/- ===== Definitions.lean ===== -/

namespace EDEN

def forceConvention : ChemLean.Kernel.QuantityConvention :=
  ⟨"F", "Eh/a0", "-dE/dR"⟩

theorem stationary_path {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (energy : ℝ × V → ℝ) (state : ℝ → V) (x : ℝ) (velocity : V)
    (L : (ℝ × V) →L[ℝ] ℝ) (hEnergy : HasFDerivAt energy L (x, state x))
    (hState : HasDerivAt state velocity x) (hStationary : L (0, velocity) = 0) :
    HasDerivAt (fun t => energy (t, state t)) (L (1, 0)) x := by
  have hPath := (hasDerivAt_id x).prodMk hState
  have h := hEnergy.comp_hasDerivAt x hPath
  have hsplit : ((1 : ℝ), velocity) = (1, 0) + (0, velocity) := by simp
  change HasDerivAt (fun t => energy (t, state t)) (L (1, velocity)) x at h
  rwa [hsplit, map_add, hStationary, add_zero] at h

theorem nonlocal_observable_witness :
    ∃ (u v : Bool → ℝ),
      (u false ^ 2 + u true ^ 2) / 2 = 1 ∧
      (v false ^ 2 + v true ^ 2) / 2 = 1 ∧
      (∀ i, u i ^ 2 = v i ^ 2) ∧
      (u false * u true + u true * u false) / 2 ≠
        (v false * v true + v true * v false) / 2 := by
  refine ⟨fun _ => 1, fun i => if i then -1 else 1, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro i
    cases i <;> norm_num
  · norm_num

end EDEN

/- ===== Proofs/EDensity.lean ===== -/

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace EDEN

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def electronDensity (N : ℕ) (ν : Measure Y) (ψ : X × Y → ℂ) (r : X) : ℝ :=
  (N : ℝ) * ∫ y, ‖ψ (r, y)‖ ^ 2 ∂ν

omit [MeasurableSpace X] in
theorem electronDensity_nonneg (N : ℕ) (ν : Measure Y) (ψ : X × Y → ℂ) (r : X) :
    0 ≤ electronDensity N ν ψ r :=
  mul_nonneg (Nat.cast_nonneg N) (integral_nonneg fun _ => sq_nonneg _)

theorem electronDensity_mass (N : ℕ) (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (ψ : X × Y → ℂ) (hL1 : Integrable (fun z => ‖ψ z‖ ^ 2) (μ.prod ν))
    (hunit : ∫ z, ‖ψ z‖ ^ 2 ∂μ.prod ν = 1) :
    ∫ r, electronDensity N ν ψ r ∂μ = (N : ℝ) := by
  simp only [electronDensity, integral_const_mul]
  rw [← integral_prod _ hL1, hunit, mul_one]

theorem local_expectation (N : ℕ) (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (ψ : X × Y → ℂ) (w : X → ℝ)
    (hw : Integrable (fun z => w z.1 * ‖ψ z‖ ^ 2) (μ.prod ν)) :
    ∫ r, w r * electronDensity N ν ψ r ∂μ =
      N * ∫ z, w z.1 * ‖ψ z‖ ^ 2 ∂μ.prod ν := by
  rw [integral_prod _ hw, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  simp only [electronDensity, integral_const_mul]
  ac_rfl

theorem positive_density_somewhere {N : ℕ} (hN : 0 < N)
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (ψ : X × Y → ℂ)
    (hL1 : Integrable (fun z => ‖ψ z‖ ^ 2) (μ.prod ν))
    (hunit : ∫ z, ‖ψ z‖ ^ 2 ∂μ.prod ν = 1) :
    ∃ r, 0 < electronDensity N ν ψ r := by
  by_contra! hn
  have hz (r : X) : electronDensity N ν ψ r = 0 :=
    le_antisymm (hn r) (electronDensity_nonneg N ν ψ r)
  have hm := electronDensity_mass N μ ν ψ hL1 hunit
  simp_rw [hz, integral_zero] at hm
  exact (Nat.cast_ne_zero.mpr hN.ne') hm.symm

omit [MeasurableSpace X] in
theorem electronDensity_spin_sum {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype S] (N : ℕ) (ν : Measure Y) [SFinite ν] (ψ : X × (S × Y) → ℂ) (r : X)
    (hr : Integrable (fun z : S × Y => ‖ψ (r, z)‖ ^ 2) (Measure.count.prod ν)) :
    electronDensity N (Measure.count.prod ν) ψ r =
      N * ∑ s : S, ∫ y, ‖ψ (r, s, y)‖ ^ 2 ∂ν := by
  unfold electronDensity
  rw [integral_prod _ hr, integral_count]

theorem total_local_expectation (N : ℕ) (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (ψ : X × Y → ℂ) (w : X → ℝ) (swap : Fin N → (X × Y ≃ᵐ X × Y))
    (hperm : ∀ i, MeasurePreserving (swap i) (μ.prod ν) (μ.prod ν))
    (hexchange : ∀ i, ∀ᵐ z ∂μ.prod ν, ‖ψ (swap i z)‖ ^ 2 = ‖ψ z‖ ^ 2)
    (hw : Integrable (fun z => w z.1 * ‖ψ z‖ ^ 2) (μ.prod ν))
    (hlabels : ∀ i, Integrable (fun z => w (swap i z).1 * ‖ψ z‖ ^ 2) (μ.prod ν)) :
    ∫ z, (∑ i, w (swap i z).1) * ‖ψ z‖ ^ 2 ∂μ.prod ν =
      ∫ r, w r * electronDensity N ν ψ r ∂μ := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hlabels i), local_expectation N μ ν ψ w hw]
  have heq (i : Fin N) : ∫ z, w (swap i z).1 * ‖ψ z‖ ^ 2 ∂μ.prod ν =
      ∫ z, w z.1 * ‖ψ z‖ ^ 2 ∂μ.prod ν := by
    rw [← (hperm i).integral_comp' (fun z => w z.1 * ‖ψ z‖ ^ 2)]
    apply integral_congr_ae
    filter_upwards [hexchange i] with z hz using congrArg (w (swap i z).1 * ·) hz.symm
  simp [heq]

theorem normalized_example (N : ℕ) :
    (∫ _z : Unit × Unit, ‖(1 : ℂ)‖ ^ 2 ∂(Measure.dirac ()).prod (Measure.dirac ())) = 1 ∧
    (∫ r : Unit, electronDensity N (Measure.dirac ()) (fun _ => (1 : ℂ)) r
      ∂Measure.dirac ()) = N := by
  constructor
  · simp
  · simp [electronDensity]

end EDEN

end

/- ===== Proofs/EForce.lean ===== -/

noncomputable section
open MeasureTheory
namespace EDEN
abbrev Point := EuclideanSpace ℝ (Fin 3)

def coulombDirection (d v : Point) : ℝ :=
  inner ℝ d v / ‖d‖ ^ 3

def electronicGradient (ρ : Point → ℝ) (Z : ℝ) (R v : Point) : ℝ :=
  Z * ∫ r, ρ r * coulombDirection (R - r) v

def nuclearRepulsion {n : ℕ} (Z : Fin n → ℝ) (R : Fin n → Point)
    (a : Fin n) (v : Point) : ℝ :=
  ∑ b ∈ Finset.univ.erase a, Z a * Z b * coulombDirection (R a - R b) v

def nuclearEnergyPath {n : ℕ} (Z : Fin n → ℝ) (R : Fin n → Point)
    (a : Fin n) (v : Point) (t : ℝ) : ℝ :=
  ∑ b ∈ Finset.univ.erase a, Z a * Z b / ‖(R a - R b) + t • v‖

theorem pairEnergy_hasDerivAt (d v : Point) (q : ℝ) (hd : d ≠ 0) :
    HasDerivAt (fun t : ℝ => q / ‖d + t • v‖) (-(q * coulombDirection d v)) 0 := by
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hline : HasDerivAt (fun t : ℝ => d + t • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add d)
  have hs := hline.norm_sq.sqrt (by simpa using pow_ne_zero 2 hn)
  have hnorm : HasDerivAt (fun t : ℝ => ‖d + t • v‖)
      ((2 * inner ℝ d v) / (2 * ‖d‖)) 0 := by
    simpa only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] using hs
  have hquot := (hasDerivAt_const (0 : ℝ) q).div hnorm (by simpa using hn)
  convert hquot using 1
  simp [coulombDirection]
  field_simp

theorem nuclearEnergy_hasDerivAt {n : ℕ} (Z : Fin n → ℝ) (R : Fin n → Point)
    (a : Fin n) (v : Point) (hsep : ∀ b, b ≠ a → R a ≠ R b) :
    HasDerivAt (nuclearEnergyPath Z R a v) (-nuclearRepulsion Z R a v) 0 := by
  unfold nuclearEnergyPath nuclearRepulsion
  rw [← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum fun b hb =>
    pairEnergy_hasDerivAt _ _ _ (sub_ne_zero.mpr (hsep b (Finset.mem_erase.mp hb).1))

theorem force_and_balance {n : ℕ} (ρ : Point → ℝ) (Z : Fin n → ℝ)
    (R : Fin n → Point) (a : Fin n) (v : Point) (electronic : ℝ → ℝ)
    (hsep : ∀ b, b ≠ a → R a ≠ R b)
    (he : HasDerivAt electronic (electronicGradient ρ (Z a) (R a) v) 0) :
    let total := electronic + nuclearEnergyPath Z R a v;
    deriv total 0 = electronicGradient ρ (Z a) (R a) v - nuclearRepulsion Z R a v ∧
    -deriv total 0 = nuclearRepulsion Z R a v - electronicGradient ρ (Z a) (R a) v ∧
    (deriv total 0 = 0 ↔ electronicGradient ρ (Z a) (R a) v = nuclearRepulsion Z R a v) := by
  dsimp only
  rw [(he.add (nuclearEnergy_hasDerivAt Z R a v hsep)).deriv]
  exact ⟨by ring, by ring, by rw [← sub_eq_add_neg, sub_eq_zero]⟩

theorem outward_pair_positive (d : Point) (q : ℝ) (hd : d ≠ 0) (hq : 0 < q) :
    0 < -deriv (fun t : ℝ => q / ‖d + t • d‖) 0 := by
  rw [(pairEnergy_hasDerivAt d d q hd).deriv, neg_neg]
  exact mul_pos hq (div_pos (real_inner_self_pos.mpr hd) (pow_pos (norm_pos_iff.mpr hd) _))

theorem electronicGradient_congr_ae {ρ σ : Point → ℝ} (h : ρ =ᵐ[volume] σ)
    (Z : ℝ) (R v : Point) : electronicGradient ρ Z R v = electronicGradient σ Z R v := by
  unfold electronicGradient
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with r hr
  rw [hr]

theorem exists_outward_pair :
    ∃ d : Point, d ≠ 0 ∧ 0 < -deriv (fun t : ℝ => (1 : ℝ) / ‖d + t • d‖) 0 := by
  obtain ⟨d, hd⟩ := exists_ne (0 : Point)
  exact ⟨d, hd, outward_pair_positive d 1 hd zero_lt_one⟩

end EDEN



end

/- ===== Proofs/ECoulomb.lean ===== -/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace EDEN

def attractionIntegrand (ρ : Point → ℝ) (Z : ℝ) (R v : Point) (t : ℝ) (r : Point) : ℝ :=
  -(Z * ρ r) / ‖(R - r) + t • v‖

theorem fixedDensity_hasDerivAt (ρ : Point → ℝ) (Z : ℝ) (R v : Point) (hρ : Measurable ρ)
    (s : Set ℝ) (hs : s ∈ 𝓝 0) (bound : Point → ℝ)
    (henergy : Integrable (attractionIntegrand ρ Z R v 0))
    (hlip : ∀ᵐ r, LipschitzOnWith (Real.nnabs (bound r))
      (fun t => attractionIntegrand ρ Z R v t r) s) (hbound : Integrable bound) :
    HasDerivAt (fun t => ∫ r, attractionIntegrand ρ Z R v t r)
      (electronicGradient ρ Z R v) 0 := by
  have hm (t : ℝ) : AEStronglyMeasurable (attractionIntegrand ρ Z R v t) volume := by
    apply Measurable.aestronglyMeasurable
    unfold attractionIntegrand
    fun_prop
  have hd : AEStronglyMeasurable (fun r => Z * ρ r * coulombDirection (R - r) v) volume := by
    apply Measurable.aestronglyMeasurable
    unfold coulombDirection
    fun_prop
  have hp : ∀ᵐ r, HasDerivAt (fun t => attractionIntegrand ρ Z R v t r)
      (Z * ρ r * coulombDirection (R - r) v) 0 := by
    filter_upwards [volume.ae_ne R] with r hr
    simpa [attractionIntegrand] using
      pairEnergy_hasDerivAt (R - r) v (-(Z * ρ r)) (sub_ne_zero.mpr hr.symm)
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip hs
    (Eventually.of_forall hm) henergy hd hlip hbound hp).2
  simpa only [electronicGradient, mul_assoc, integral_const_mul] using h

end EDEN

end

/- ===== Statements.lean ===== -/

noncomputable section
open MeasureTheory
namespace EDEN

open Filter
open scoped Topology

theorem fixed_state_coulomb {ρ : Point → ℝ} (Z : ℝ) (R v : Point)
    (f : ℝ → ℝ) (c : ℝ) (hρ : Measurable ρ) (s : Set ℝ) (hs : s ∈ 𝓝 0)
    (bound : Point → ℝ) (henergy : Integrable (attractionIntegrand ρ Z R v 0))
    (hlip : ∀ᵐ r, LipschitzOnWith (Real.nnabs (bound r))
      (fun t => attractionIntegrand ρ Z R v t r) s) (hbound : Integrable bound)
    (hform : f =ᶠ[𝓝 0] fun t => c + ∫ r, attractionIntegrand ρ Z R v t r) :
    HasDerivAt f (electronicGradient ρ Z R v) 0 :=
  ((fixedDensity_hasDerivAt ρ Z R v hρ s hs bound henergy hlip hbound).const_add c).congr_of_eventuallyEq hform

theorem density_force_balance {Y V : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (N : ℕ) (ν : Measure Y) [SFinite ν] (ψ : Point × Y → ℂ)
    (hL1 : Integrable (fun z => ‖ψ z‖ ^ 2) (volume.prod ν))
    (hunit : ∫ z, ‖ψ z‖ ^ 2 ∂volume.prod ν = 1)
    {n : ℕ} (Z : Fin n → ℝ) (R : Fin n → Point) (a : Fin n) (v : Point)
    (energy : ℝ × V → ℝ) (state : ℝ → V) (velocity : V)
    (L : (ℝ × V) →L[ℝ] ℝ) (hEnergy : HasFDerivAt energy L (0, state 0))
    (hState : HasDerivAt state velocity 0) (hStationary : L (0, velocity) = 0)
    (hsep : ∀ b, b ≠ a → R a ≠ R b)
    (hweighted : Integrable (fun z : Point × Y => coulombDirection (R a - z.1) v * ‖ψ z‖ ^ 2)
      (volume.prod ν))
    (hfixed : HasDerivAt (fun t => energy (t, state 0))
      (electronicGradient (electronDensity N ν ψ) (Z a) (R a) v) 0) :
    let ρ := electronDensity N ν ψ
    let total := fun t => energy (t, state t) + nuclearEnergyPath Z R a v t
    (∫ r, ρ r) = (N : ℝ) ∧
    (-deriv total 0 = nuclearRepulsion Z R a v - electronicGradient ρ (Z a) (R a) v) ∧
    (deriv total 0 = 0 ↔ electronicGradient ρ (Z a) (R a) v = nuclearRepulsion Z R a v) ∧
    electronicGradient ρ (Z a) (R a) v =
      Z a * (N * ∫ z, coulombDirection (R a - z.1) v * ‖ψ z‖ ^ 2 ∂volume.prod ν) := by
  have hconstant := stationary_path energy (fun _ => state 0) 0 0 L
    hEnergy (hasDerivAt_const _ _) L.map_zero
  have hpath := stationary_path energy state 0 velocity L hEnergy hState hStationary
  rw [hconstant.unique hfixed] at hpath
  obtain ⟨_, hf, hb⟩ := force_and_balance _ Z R a v _ hsep hpath
  refine ⟨electronDensity_mass N volume ν ψ hL1 hunit, hf, hb, ?_⟩
  unfold electronicGradient
  congr 1
  simp_rw [mul_comm (electronDensity N ν ψ _)]
  exact
    (local_expectation N volume ν ψ (fun r => coulombDirection (R a - r) v) hweighted)

end EDEN




end

/- ===== Proofs/ESlater.lean ===== -/

open MeasureTheory
open scoped ComplexConjugate BigOperators

namespace EDEN

noncomputable def signedMinor {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) : ℂ :=
  (-1) ^ i.val * (A.submatrix Fin.succ i.succAbove).det

theorem slater_laplace {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    A.det = ∑ i, A 0 i * signedMinor A i := by
  rw [Matrix.det_succ_row_zero]
  exact Finset.sum_congr rfl fun i _ => by unfold signedMinor; ring

private theorem integral_normSq_sum {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Y] (μ : Measure Y) (a : ι → ℂ) (c : ι → Y → ℂ) (k : ℝ)
    (hint : ∀ i j, Integrable (fun y => conj (c i y) * c j y) μ)
    (hgram : ∀ i j, (∫ y, conj (c i y) * c j y ∂μ) = if i = j then (k : ℂ) else 0) :
    (∫ y, Complex.normSq (∑ i, a i * c i y) ∂μ) = k * ∑ i, Complex.normSq (a i) := by
  let term (i j : ι) (y : Y) := (conj (a i) * a j) * (conj (c i y) * c j y)
  have ht (i j : ι) : Integrable (term i j) μ := (hint i j).const_mul _
  have hex (y : Y) : (Complex.normSq (∑ i, a i * c i y) : ℂ) = ∑ i, ∑ j, term i j y := by
    rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, map_mul]
    exact Finset.sum_congr rfl fun j _ => by unfold term; ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hex]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ht i j))]
  simp_rw [integral_finsetSum _ (fun j _ => ht _ j)]
  simp only [term, integral_const_mul, hgram, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.sum_mul, ← Complex.normSq_eq_conj_mul_self]
  push_cast
  ring

theorem slater_occupied_density {n : ℕ} {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (A : Y → Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (a : Fin (n+1) → ℂ)
    (hrow : ∀ y i, A y 0 i = a i)
    (hint : ∀ i j, Integrable (fun y => conj (signedMinor (A y) i) * signedMinor (A y) j) μ)
    (hgram : ∀ i j, (∫ y, conj (signedMinor (A y) i) * signedMinor (A y) j ∂μ) =
      if i = j then (n.factorial : ℂ) else 0) :
    ((n + 1 : ℕ) : ℝ) * (∫ y, Complex.normSq (A y).det ∂μ) / (n+1).factorial =
      ∑ i, Complex.normSq (a i) := by
  simp_rw [slater_laplace, hrow]
  rw [integral_normSq_sum μ a (fun i y => signedMinor (A y) i) n.factorial hint (by simpa using hgram)]
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hF : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp


theorem slater_spin_sum {n : ℕ} {S : Type*} [Fintype S] (a : S → Fin (n+1) → ℂ)
    (ρ : S → ℝ) (h : ∀ s, ρ s = ∑ i, Complex.normSq (a s i)) :
    ∑ s, ρ s = ∑ i, ∑ s, Complex.normSq (a s i) := by
  simp_rw [h]
  exact Finset.sum_comm

theorem slater_two_orbitals {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (u v : Y → ℂ) (a b : ℂ)
    (hint : ∀ i j : Fin 2, Integrable (fun y => conj (![u y, v y] i) * ![u y, v y] j) μ)
    (hov : ∀ i j : Fin 2, (∫ y, conj (![u y, v y] i) * ![u y, v y] j ∂μ) =
      if i = j then 1 else 0) :
    (∫ y, Complex.normSq (a * v y - b * u y) ∂μ) = Complex.normSq a + Complex.normSq b := by
  let coeff : Fin 2 → ℂ := ![-b, a]
  have h := integral_normSq_sum μ coeff (fun i y => ![u y, v y] i) 1 hint (by simpa using hov)
  simpa [coeff, Fin.sum_univ_two, sub_eq_add_neg, add_comm, mul_comm] using h

end EDEN

/- ===== Proofs/EGram.lean ===== -/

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

/- ===== Proofs/EGeometry.lean ===== -/

open MeasureTheory
noncomputable section
namespace EDEN

def balancedConfigurations {n : ℕ} (D : Set (Fin n → Point))
    (Z : Fin n → ℝ) (ρ : (Fin n → Point) → Point → ℝ) : Set (Fin n → Point) :=
  {R | R ∈ D ∧ ∀ a v, electronicGradient (ρ R) (Z a) (R a) v = nuclearRepulsion Z R a v}

theorem balancedConfigurations_congr_ae {n : ℕ} (D : Set (Fin n → Point))
    (Z : Fin n → ℝ) {ρ σ : (Fin n → Point) → Point → ℝ}
    (h : ∀ R ∈ D, ρ R =ᵐ[volume] σ R) :
    balancedConfigurations D Z ρ = balancedConfigurations D Z σ := by
  ext R
  constructor
  · rintro ⟨hD, hb⟩
    exact ⟨hD, fun a v => (electronicGradient_congr_ae (h R hD) _ _ _).symm.trans (hb a v)⟩
  · rintro ⟨hD, hb⟩
    exact ⟨hD, fun a v => (electronicGradient_congr_ae (h R hD) _ _ _).trans (hb a v)⟩

theorem balancedConfigurations_eq_stationary {n : ℕ} (D : Set (Fin n → Point))
    (Z : Fin n → ℝ) (ρ : (Fin n → Point) → Point → ℝ)
    (electronic : (Fin n → Point) → Fin n → Point → ℝ → ℝ)
    (hsep : ∀ R ∈ D, Function.Injective R)
    (he : ∀ R ∈ D, ∀ a v,
      HasDerivAt (electronic R a v) (electronicGradient (ρ R) (Z a) (R a) v) 0) :
    balancedConfigurations D Z ρ =
      {R ∈ D | ∀ a v, deriv (electronic R a v + nuclearEnergyPath Z R a v) 0 = 0} := by
  have hequiv (R : Fin n → Point) (hR : R ∈ D) (a : Fin n) (v : Point) :=
    (force_and_balance (ρ R) Z R a v (electronic R a v)
      (fun _ h => (hsep R hR).ne h.symm) (he R hR a v)).2.2
  ext R
  constructor
  · rintro ⟨hD, hb⟩
    exact ⟨hD, fun a v => (hequiv R hD a v).mpr (hb a v)⟩
  · rintro ⟨hD, hs⟩
    exact ⟨hD, fun a v => (hequiv R hD a v).mp (hs a v)⟩

end EDEN

end

/- ===== Proofs/EWitness.lean ===== -/

noncomputable section
open MeasureTheory Metric Set
namespace EDEN

theorem normalized_spatial_witness :
    ∃ ψ : Point × Unit → ℂ,
      Integrable (fun z => ‖ψ z‖ ^ 2) (volume.prod (Measure.dirac ())) ∧
      (∫ z, ‖ψ z‖ ^ 2 ∂volume.prod (Measure.dirac ())) = 1 := by
  classical
  let B := ball (0 : Point) 1
  let m := volume.real B
  have hB : MeasurableSet B := measurableSet_ball
  have hfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : 0 < m := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' hfin
  let ψ : Point × Unit → ℂ := fun z =>
    B.indicator (fun _ => (Real.sqrt m⁻¹ : ℂ)) z.1
  let f : Point → ℝ := B.indicator (fun _ => m⁻¹)
  have hsq (z : Point × Unit) : ‖ψ z‖ ^ 2 = f z.1 := by
    by_cases hz : z.1 ∈ B
    · simp [ψ, f, hz, Real.sq_sqrt hpos.le]
    · simp [ψ, f, hz]
  refine ⟨ψ, ?_, ?_⟩
  · simp_rw [hsq]
    exact ((integrableOn_const hfin).integrable_indicator hB).comp_fst _
  · simp_rw [hsq]
    rw [integral_fun_fst, show (∫ x, f x) = 1 by
      rw [show f = B.indicator (fun _ => m⁻¹) by rfl, integral_indicator hB,
        setIntegral_const, smul_eq_mul]
      exact mul_inv_cancel₀ hpos.ne']
    simp

theorem density_force_witness :
    ∃ ψ : Point × Unit → ℂ,
      (∫ z, ‖ψ z‖ ^ 2 ∂volume.prod (Measure.dirac ())) = 1 ∧
      (∫ r, electronDensity 1 (Measure.dirac ()) ψ r) = 1 ∧
      (deriv (fun t : ℝ => 0 + nuclearEnergyPath (fun _ : Fin 1 => 1)
        (fun _ => 0) 0 0 t) 0 = 0 ↔
        electronicGradient (electronDensity 1 (Measure.dirac ()) ψ) 1 0 0 =
          nuclearRepulsion (fun _ : Fin 1 => 1) (fun _ => 0) 0 0) := by
  obtain ⟨ψ, hL1, hu⟩ := normalized_spatial_witness
  have h := density_force_balance 1 (Measure.dirac ()) ψ hL1 hu
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ => (0 : Point)) 0 0
    (fun _ : ℝ × ℝ => (0 : ℝ)) (fun _ => (0 : ℝ)) 0 0
    (hasFDerivAt_const _ _) (hasDerivAt_const _ _) (by simp)
    (fun b hb => (hb (Subsingleton.elim _ _)).elim)
    (by simp [coulombDirection])
    (by simpa [electronicGradient, coulombDirection] using hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact ⟨ψ, hu, by simpa using h.1, h.2.2.1⟩

end EDEN


end
