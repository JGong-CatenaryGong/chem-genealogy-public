/-
  Copy of the accepted right interface — do not edit declarations.

  theory_no: TH-000060
  version:   3
  submission_id: sub_c3f583fcfd183798c75321d8
  repo_path: theories/TH-000060/v3/submissions/sub_c3f583fcfd183798c75321d8
  source files: Definitions.lean, Statements.lean, Proofs/Eightfold.lean, Proofs/Witness.lean

  Declaration names and signatures are kept verbatim; the proofs are copied as well.
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import ChemLean.Kernel.Symmetry

namespace ERISYM

open MeasureTheory

abbrev Quartet (ι : Type*) := (ι × ι) × (ι × ι)

noncomputable def integrand {ι X : Type*} [PseudoMetricSpace X] (χ : ι → X → ℝ)
    (q : Quartet ι) (x y : X) : ℝ :=
  (χ q.1.1 x * χ q.1.2 x) * (dist x y)⁻¹ * (χ q.2.1 y * χ q.2.2 y)

noncomputable def eri {ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (χ : ι → X → ℝ) (q : Quartet ι) : ℝ :=
  ∫ x, ∫ y, integrand χ q x y ∂μ ∂μ

def variants {ι : Type*} (q : Quartet ι) : List (Quartet ι) :=
  let (a, b) := q
  [(a,b), (a.swap,b), (a,b.swap), (a.swap,b.swap),
   (b,a), (b.swap,a), (b,a.swap), (b.swap,a.swap)]

end ERISYM

namespace ERISYM

def Eightfold {ι : Type*} (v : Quartet ι → ℝ) (a b : ι × ι) : Prop :=
  v (a,b) = v (a.swap,b) ∧ v (a,b) = v (a,b.swap) ∧
  v (a,b) = v (a.swap,b.swap) ∧ v (a,b) = v (b,a) ∧
  v (a,b) = v (b.swap,a) ∧ v (a,b) = v (b,a.swap) ∧
  v (a,b) = v (b.swap,a.swap)

end ERISYM

namespace ERISYM

open MeasureTheory

variable {ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
variable (μ : Measure X) (χ : ι → X → ℝ)

theorem flipLeft (a b : ι × ι) :
    eri μ χ (a,b) = eri μ χ (a.swap,b) := by
  have e (x y : X) : integrand χ (a,b) x y = integrand χ (a.swap,b) x y := by
    simp only [integrand, Prod.swap]
    rw [mul_comm (χ a.1 x) (χ a.2 x)]
  simp only [eri, e]

theorem flipRight (a b : ι × ι) :
    eri μ χ (a,b) = eri μ χ (a,b.swap) := by
  have e (x y : X) : integrand χ (a,b) x y = integrand χ (a,b.swap) x y := by
    simp only [integrand, Prod.swap]
    rw [mul_comm (χ b.1 y) (χ b.2 y)]
  simp only [eri, e]

variable [SFinite μ]

theorem exchangePairs (a b : ι × ι)
    (h : Integrable (Function.uncurry (integrand χ (a,b))) (μ.prod μ)) :
    eri μ χ (a,b) = eri μ χ (b,a) := by
  unfold eri
  rw [integral_integral_swap h]
  apply congrArg (fun f : X → ℝ => ∫ x, f x ∂μ)
  funext x
  apply congrArg (fun f : X → ℝ => ∫ y, f y ∂μ)
  funext y
  simp only [integrand]
  rw [dist_comm y x]
  ac_rfl

theorem eightfold (a b : ι × ι)
    (h : Integrable (Function.uncurry (integrand χ (a,b))) (μ.prod μ)) :
    Eightfold (eri μ χ) a b := by
  have e := exchangePairs μ χ a b h
  exact ⟨flipLeft μ χ a b, flipRight μ χ a b,
    (flipLeft μ χ a b).trans (flipRight μ χ a.swap b), e,
    e.trans (flipLeft μ χ b a), e.trans (flipRight μ χ b a),
    (e.trans (flipLeft μ χ b a)).trans (flipRight μ χ b.swap a)⟩

theorem valueOnVariants (q p : Quartet ι)
    (h : Integrable (Function.uncurry (integrand χ q)) (μ.prod μ))
    (hp : p ∈ variants q) : eri μ χ p = eri μ χ q := by
  obtain ⟨a,b⟩ := q
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := eightfold μ χ a b h
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [rfl, h₁.symm, h₂.symm, h₃.symm, h₄.symm, h₅.symm, h₆.symm, h₇.symm]

theorem invariantOfAction {G : Type*} [Group G] [MulAction G (Quartet ι)]
    (h : ∀ q, Integrable (Function.uncurry (integrand χ q)) (μ.prod μ))
    (hg : ∀ (g : G) (q : Quartet ι), g • q ∈ variants q) :
    ChemLean.Kernel.IsInvariantObservable (G := G) (eri μ χ) :=
  fun g q => valueOnVariants μ χ q (g • q) (h q) (hg g q)

theorem variants_closed {q p z : Quartet ι} (hp : p ∈ variants q) (hz : z ∈ variants p) :
    z ∈ variants q := by
  obtain ⟨⟨r,s⟩,⟨t,u⟩⟩ := q
  simp only [variants, Prod.swap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [variants, Prod.swap, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢ <;>
    tauto

theorem variantCount_le [DecidableEq ι] (q : Quartet ι) :
    (variants q).toFinset.card ≤ 8 := by
  exact (List.toFinset_card_le (variants q)).trans (by cases q; exact Nat.le_refl 8)

theorem variantCount_tight :
    (variants (((0,1),(2,3)) : Quartet Nat)).toFinset.card = 8 := by decide

theorem variantCount_repeated :
    (variants (((0,0),(0,0)) : Quartet Nat)).toFinset.card = 1 := by decide

end ERISYM

namespace ERISYM

open MeasureTheory

private theorem twoPointIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂(Measure.dirac 0 + Measure.dirac 1) = f 0 + f 1 := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp only [integral_dirac]

theorem distinctIntegralWitness :
    ∃ (μ : Measure ℝ) (χ : Bool → ℝ → ℝ),
      (∀ q, Integrable (Function.uncurry (integrand χ q)) (μ.prod μ)) ∧
      eri μ χ ((false,false),(false,false)) = 0 ∧
      eri μ χ ((false,false),(true,true)) = 1 ∧
      Eightfold (eri μ χ) (false,false) (true,true) := by
  let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
  let χ : Bool → ℝ → ℝ := fun i x => if i then x else 1 - x
  have h (q : Quartet Bool) :
      Integrable (Function.uncurry (integrand χ q)) (μ.prod μ) := by
    simp only [μ, Measure.add_prod, Measure.prod_add, Measure.dirac_prod_dirac,
      integrable_add_measure]
    exact ⟨⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩,
      ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩⟩
  refine ⟨μ, χ, h, ?_, ?_, eightfold μ χ _ _ (h _)⟩ <;>
    simp [eri, μ, twoPointIntegral, integrand, χ, Real.dist_eq]

end ERISYM