/-
Interface copy — RIGHT theory.

Source: TH-000259 "Electron Pair Density from the Second-Order Reduced Density Matrix" (PDEN2),
theory_version = 1, submission_id = sub_1641329c50292aa964f2176c,
repo_commit = cec264db2b3490628436ee0aa2b3c1fd0800dfce,
repo_path = theories/TH-000259/v1/submissions/sub_1641329c50292aa964f2176c.

Verbatim concatenation of the accepted artifact's `Definitions.lean`, `Proofs/Basic.lean`,
`Proofs/Measure.lean`, `Proofs/Main.lean`, `Proofs/Witness.lean`, `Statements.lean`,
`Proofs.lean` and `Theory.lean` (in dependency order); only the local `import` lines
were hoisted to the top, no declaration name or signature is changed and no proof is
edited.
-/

import ChemLean.Kernel.Dimensions
import ChemLean.Kernel.Units
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Data.Set.Card
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/- ===== verbatim copy: right `Definitions.lean` ===== -/
/-!
# Electron pair density from the second-order reduced density matrix (TH-000259) — definitions

The one-particle coordinate type `X` is abstract and carries a measure `μ`; it may be a
spin-suppressed spatial coordinate space such as `ℝ³` with Lebesgue measure, or a space that
includes spin.  For `N = n + 2` electrons, `withPair r₁ r₂ z` inserts the two distinguished
coordinates `r₁, r₂` in the first two slots and the remaining `n` coordinates in `z`.

The second-order reduced density matrix kernel is defined by the card's reduction integral;
the electron pair density is its diagonal.  The nonnegative-integral version `pairDensityE`
is used to apply Tonelli's theorem without extra integrability assumptions.

电子坐标类型 `X` 保持抽象并带有测度 `μ`；它可以是忽略自旋的三维空间坐标（如带 Lebesgue
测度的 `ℝ³`），也可以包含自旋。对 `N = n + 2` 个电子，`withPair r₁ r₂ z` 把两个指定坐标
`r₁, r₂` 放在前两个位置，其余 `n` 个坐标放在 `z` 中。

二阶约化密度矩阵核由卡片中的约化积分定义；电子对密度是它的对角元。非负积分版本
`pairDensityE` 用于直接应用 Tonelli 定理，而不引入额外的可积性假设。
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace PDEN2

/-- Number of ordered electron pairs `N(N-1)`. -/
def orderedPairCount (N : ℕ) : ℕ := N * (N - 1)

/-- Number of unique electron pairs `N(N-1)/2`. -/
def uniquePairCount (N : ℕ) : ℕ := orderedPairCount N / 2

/-- Insert the two distinguished coordinates `r₁, r₂` in the first two slots of an
`N = n + 2` electron coordinate list, with the remaining `n` coordinates `z`. -/
def withPair {X : Type*} {n : ℕ} (r1 r2 : X) (z : Fin n → X) : Fin (n + 2) → X :=
  Fin.cons r1 (Fin.cons r2 z)

/-- Antisymmetry of an `N`-electron wavefunction under swapping any two electrons. -/
def IsAntisymmetric {X : Type*} {N : ℕ} (Ψ : (Fin N → X) → ℂ) : Prop :=
  ∀ (i j : Fin N) (x : Fin N → X), i ≠ j →
    Ψ (fun k => x (Equiv.swap i j k)) = - Ψ x

/-- Normalization `∫⁻ |Ψ|² = 1` with respect to the `N`-fold product measure. -/
def IsNormalized {X : Type*} [MeasurableSpace X] {N : ℕ} (μ : Measure X)
    (Ψ : (Fin N → X) → ℂ) : Prop :=
  ∫⁻ x : Fin N → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
    ∂(Measure.pi fun _ : Fin N => μ) = 1

/-- The second-order reduced density matrix kernel
`γ₂(r₁,r₂,r₁',r₂') = N(N-1) ∫ Ψ*(r₁',r₂',z) Ψ(r₁,r₂,z) dz`. -/
def twoRDM {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 r1' r2' : X) : ℂ :=
  (orderedPairCount (n + 2) : ℂ) *
    ∫ z : Fin n → X,
      conj (Ψ (withPair r1' r2' z)) * Ψ (withPair r1 r2 z)
        ∂(Measure.pi fun _ : Fin n => μ)

/-- The diagonal electron pair density
`γ₂(r₁,r₂) = N(N-1) ∫ |Ψ(r₁,r₂,z)|² dz`. -/
def pairDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 : X) : ℝ :=
  (orderedPairCount (n + 2) : ℝ) *
    ∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
      ∂(Measure.pi fun _ : Fin n => μ)

/-- The unnormalized inner integral, written as an extended nonnegative integral. -/
def rawPairDensityE {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 : X) : ℝ≥0∞ :=
  ∫⁻ z : Fin n → X, ENNReal.ofReal (‖Ψ (withPair r1 r2 z)‖ ^ 2)
    ∂(Measure.pi fun _ : Fin n => μ)

/-- The pair density written as an extended nonnegative integral. -/
def pairDensityE {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 : X) : ℝ≥0∞ :=
  (orderedPairCount (n + 2) : ℝ≥0∞) * rawPairDensityE μ n Ψ r1 r2

/-- Measurable equivalence splitting an `n+2`-electron coordinate list into the first two
coordinates and the remaining `n` coordinates. -/
def pairConfigEquiv (X : Type*) [MeasurableSpace X] (n : ℕ) :
    ((X × X) × (Fin n → X)) ≃ᵐ (Fin (n + 2) → X) :=
  (MeasurableEquiv.prodAssoc (α := X) (β := X) (γ := Fin n → X)).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl X)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm)).trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) 0).symm))

/-- Atomic-unit convention recorded for the spin-suppressed pair density. -/
def atomicUnits : ChemLean.Kernel.QuantityConvention :=
  { symbol := "γ₂",
    unit := "bohr⁻⁶ (spin-suppressed pair density)",
    reference := "atomic units: length in bohr, energy in hartree" }

/-- Dimension of the spin-suppressed three-dimensional pair density, `L⁻⁶`. -/
def pairDensityDim : ChemLean.Kernel.Dimension :=
  ChemLean.Kernel.Dimension.pow ChemLean.Kernel.Dimension.volume (-2)

end PDEN2


/- ===== verbatim copy: right `Proofs/Basic.lean` ===== -/
/-!
# Basic electron-pair counts (TH-000259)

For `N` electrons there are `N(N-1)` ordered pairs and `N(N-1)/2` unique unordered pairs.
The theorem `uniquePairCount_two_mul` proves that twice the unique-pair count is exactly the
ordered-pair count.
-/

noncomputable section

namespace PDEN2

/-- For `N = n + 2`, the ordered pair count is `(n + 2)(n + 1)`. -/
theorem orderedPairCount_succ_succ (n : ℕ) :
    orderedPairCount (n + 2) = (n + 2) * (n + 1) := by
  simp [orderedPairCount]

/-- The ordered pair count is positive for every `N = n + 2 ≥ 2`. -/
theorem orderedPairCount_pos (n : ℕ) :
    0 < orderedPairCount (n + 2) := by
  rw [orderedPairCount_succ_succ]
  positivity

/-- Twice the number of unique electron pairs equals the number of ordered electron pairs. -/
theorem uniquePairCount_two_mul (N : ℕ) :
    2 * uniquePairCount N = orderedPairCount N := by
  unfold uniquePairCount orderedPairCount
  have hdiv : 2 ∣ N * (N - 1) := Nat.two_dvd_mul_sub_one N
  rw [Nat.mul_div_cancel' hdiv]

/-- The spin-suppressed three-dimensional pair density has dimension `L⁻⁶`. -/
theorem pairDensityDim_eq : pairDensityDim = { L := -6 } := by
  ext <;> simp [pairDensityDim, ChemLean.Kernel.Dimension.pow, ChemLean.Kernel.Dimension.volume]

end PDEN2


/- ===== verbatim copy: right `Proofs/Measure.lean` ===== -/
/-!
# Measure-theoretic reduction and Tonelli/Fubini proofs (TH-000259)

This file proves the reduction identity for the pair density.  The key steps are:

1. `pairConfigEquiv` identifies an `(n+2)`-electron coordinate tuple with the pair of
   distinguished coordinates and the remaining `n` coordinates, and preserves the product
   measure.
2. Tonelli's theorem rewrites the iterated nonnegative integral into the full `N`-electron
   integral.
3. Under normalization `∫⁻ |Ψ|² = 1`, the double integral of `pairDensityE` is `N(N-1)`.
4. The real-valued Bochner-integral version follows from the same reduction and the
   normalization hypothesis.

The main theorem of the file is `pairDensity_integral_eq_of_normalized`; the conclusion
`pairDensityE_integral_eq` is its extended-nonnegative-integral counterpart.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate
open Function

namespace PDEN2

variable {X : Type*} [MeasurableSpace X]

/-- On a split coordinate tuple, `pairConfigEquiv` returns the original `n+2` coordinates. -/
lemma pairConfigEquiv_apply (n : ℕ) (r1 r2 : X) (z : Fin n → X) :
    pairConfigEquiv X n ((r1, r2), z) = withPair r1 r2 z := by
  ext i
  have hpair : (MeasurableEquiv.prodCongr (MeasurableEquiv.refl X)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm))
        (MeasurableEquiv.prodAssoc ((r1, r2), z)) = (r1, Fin.cons r2 z) := by
    simp [MeasurableEquiv.prodCongr, MeasurableEquiv.prodAssoc,
      MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Prod.map]
  simp [pairConfigEquiv, withPair, hpair]

/-- The coordinate-splitting equivalence preserves the product measure. -/
theorem pairConfigEquiv_measurePreserving (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (pairConfigEquiv X n)
      ((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ))
      (Measure.pi fun _ : Fin (n + 2) => μ) := by
  have hAssoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : ((X × X) × (Fin n → X)) ≃ᵐ X × (X × (Fin n → X)))
      ((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ))
      (μ.prod (μ.prod (Measure.pi fun _ : Fin n => μ))) :=
    measurePreserving_prodAssoc μ μ (Measure.pi fun _ : Fin n => μ)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm
      (μ.prod (Measure.pi fun _ : Fin n => μ))
      (Measure.pi fun _ : Fin (n + 1) => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) 0).symm
      (μ.prod (Measure.pi fun _ : Fin (n + 1) => μ))
      (Measure.pi fun _ : Fin (n + 2) => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) 0).symm
  have hstep : MeasurePreserving
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl X)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm)) :
        X × (X × (Fin n → X)) ≃ᵐ X × (Fin (n + 1) → X))
      (μ.prod (μ.prod (Measure.pi fun _ : Fin n => μ)))
      (μ.prod (Measure.pi fun _ : Fin (n + 1) => μ)) :=
    MeasurePreserving.prod (MeasurePreserving.id μ) h2
  exact h1.comp (hstep.comp hAssoc)

/-- The full `N`-electron density `x ↦ ENNReal.ofReal ‖Ψ x‖²` is measurable. -/
lemma measurable_densityENN (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ)
    (hMeas : Measurable Ψ) :
    Measurable (fun x : Fin (n + 2) → X => ENNReal.ofReal (‖Ψ x‖ ^ 2)) := by
  have h : Measurable (fun x : Fin (n + 2) → X => ‖Ψ x‖) := hMeas.norm
  exact ENNReal.measurable_ofReal.comp (h.pow_const 2)

/-- The joint density on the split coordinates is measurable. -/
lemma measurable_jointDensity (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ)
    (hMeas : Measurable Ψ) :
    Measurable (fun p : (X × X) × (Fin n → X) =>
      ENNReal.ofReal (‖Ψ (withPair p.1.1 p.1.2 p.2)‖ ^ 2)) := by
  have hH := measurable_densityENN (X := X) n Ψ hMeas
  have hcomp : (fun p : (X × X) × (Fin n → X) =>
      ENNReal.ofReal (‖Ψ (withPair p.1.1 p.1.2 p.2)‖ ^ 2))
      = (fun x : Fin (n + 2) → X => ENNReal.ofReal (‖Ψ x‖ ^ 2)) ∘ pairConfigEquiv X n := by
    funext p
    rcases p with ⟨⟨r1, r2⟩, z⟩
    simp [pairConfigEquiv_apply]
  rw [hcomp]
  exact hH.comp (pairConfigEquiv X n).measurable

/-- Tonelli reduction for the unnormalized pair density. -/
lemma lintegral_rawPairDensityE_eq (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ) :
    ∫⁻ r1, ∫⁻ r2, rawPairDensityE μ n Ψ r1 r2 ∂μ ∂μ
      = ∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
  let G : ((X × X) × (Fin n → X)) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (‖Ψ (withPair p.1.1 p.1.2 p.2)‖ ^ 2)
  have hG : Measurable G := measurable_jointDensity n Ψ hMeas
  have hInnerMeas : Measurable (fun r : X × X =>
      ∫⁻ z : Fin n → X, G (r, z) ∂(Measure.pi fun _ : Fin n => μ)) := by
    have hcur : Measurable (Function.uncurry (fun (r : X × X) (z : Fin n → X) => G (r, z))) := by
      simpa [Function.uncurry_def] using hG
    exact hcur.lintegral_prod_right
  have hstep1 : ∫⁻ r1, ∫⁻ r2, rawPairDensityE μ n Ψ r1 r2 ∂μ ∂μ
      = ∫⁻ r : X × X, ∫⁻ z : Fin n → X, G (r, z)
          ∂(Measure.pi fun _ : Fin n => μ) ∂(μ.prod μ) := by
    simp only [rawPairDensityE, G]
    rw [← lintegral_prod (fun r : X × X =>
      ∫⁻ z : Fin n → X, ENNReal.ofReal (‖Ψ (withPair r.1 r.2 z)‖ ^ 2)
        ∂(Measure.pi fun _ : Fin n => μ)) hInnerMeas.aemeasurable]
  have hstep1' : ∫⁻ r : X × X, ∫⁻ z : Fin n → X, G (r, z)
          ∂(Measure.pi fun _ : Fin n => μ) ∂(μ.prod μ)
      = ∫⁻ p : (X × X) × (Fin n → X), G p
          ∂((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ)) :=
    (lintegral_prod G hG.aemeasurable).symm
  have hstep2 : ∫⁻ p : (X × X) × (Fin n → X), G p
      ∂((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ))
      = ∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
    have hmp := pairConfigEquiv_measurePreserving (X := X) μ n
    let H : (Fin (n + 2) → X) → ℝ≥0∞ := fun x => ENNReal.ofReal (‖Ψ x‖ ^ 2)
    have hcomp : G = H ∘ (pairConfigEquiv X n) := by
      funext p
      rcases p with ⟨⟨r1, r2⟩, z⟩
      simp [G, H, pairConfigEquiv_apply]
    rw [hcomp]
    exact hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) H
  exact hstep1.trans (hstep1'.trans hstep2)

/-- Tonelli reduction including the `N(N-1)` factor. -/
lemma lintegral_pairDensityE_eq (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ) :
    ∫⁻ r1, ∫⁻ r2, pairDensityE μ n Ψ r1 r2 ∂μ ∂μ
      = (orderedPairCount (n + 2) : ℝ≥0∞) *
          ∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
            ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
  let c : ℝ≥0∞ := orderedPairCount (n + 2)
  let G : ((X × X) × (Fin n → X)) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (‖Ψ (withPair p.1.1 p.1.2 p.2)‖ ^ 2)
  have hG : Measurable G := measurable_jointDensity n Ψ hMeas
  have hInnerMeas : Measurable (fun r : X × X =>
      ∫⁻ z : Fin n → X, G (r, z) ∂(Measure.pi fun _ : Fin n => μ)) := by
    have hcur : Measurable (Function.uncurry (fun (r : X × X) (z : Fin n → X) => G (r, z))) := by
      simpa [Function.uncurry_def] using hG
    exact hcur.lintegral_prod_right
  have hInner : Measurable (fun r1 : X =>
      ∫⁻ r2 : X, rawPairDensityE μ n Ψ r1 r2 ∂μ) := by
    have hcur : Measurable (Function.uncurry (fun (r1 r2 : X) =>
        ∫⁻ z : Fin n → X, G ((r1, r2), z) ∂(Measure.pi fun _ : Fin n => μ))) := by
      simpa [Function.uncurry_def] using hInnerMeas
    simpa [rawPairDensityE, G] using hcur.lintegral_prod_right
  calc
    ∫⁻ r1, ∫⁻ r2, pairDensityE μ n Ψ r1 r2 ∂μ ∂μ
        = ∫⁻ r1, c * ∫⁻ r2, rawPairDensityE μ n Ψ r1 r2 ∂μ ∂μ := by
            simp_rw [pairDensityE]
            refine lintegral_congr fun r1 => ?_
            exact lintegral_const_mul c (by
              have hFix : Measurable (fun r2 : X =>
                  ∫⁻ z : Fin n → X, G ((r1, r2), z)
                    ∂(Measure.pi fun _ : Fin n => μ)) :=
                hInnerMeas.comp (measurable_const.prodMk measurable_id)
              change Measurable (fun r2 : X =>
                ∫⁻ z : Fin n → X, ENNReal.ofReal (‖Ψ (withPair r1 r2 z)‖ ^ 2)
                  ∂(Measure.pi fun _ : Fin n => μ))
              exact hFix)
    _ = c * ∫⁻ r1, ∫⁻ r2, rawPairDensityE μ n Ψ r1 r2 ∂μ ∂μ :=
          lintegral_const_mul c hInner
    _ = c * ∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ) := by
          rw [lintegral_rawPairDensityE_eq μ n Ψ hMeas]
    _ = (orderedPairCount (n + 2) : ℝ≥0∞) *
          ∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
            ∂(Measure.pi fun _ : Fin (n + 2) => μ) := rfl

/-- Under normalization, the nonnegative-integral pair density integrates to `N(N-1)`. -/
theorem pairDensityE_integral_eq (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ)
    (hNorm : IsNormalized μ Ψ) :
    ∫⁻ r1, ∫⁻ r2, pairDensityE μ n Ψ r1 r2 ∂μ ∂μ
      = (orderedPairCount (n + 2) : ℝ≥0∞) := by
  rw [lintegral_pairDensityE_eq μ n Ψ hMeas]
  change (orderedPairCount (n + 2) : ℝ≥0∞) *
    (∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2)
      ∂(Measure.pi fun _ : Fin (n + 2) => μ)) = _
  rw [hNorm, mul_one]

/-- The pair density is nonnegative. -/
theorem pairDensity_nonneg (μ : Measure X) (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ)
    (r1 r2 : X) : 0 ≤ pairDensity μ n Ψ r1 r2 := by
  unfold pairDensity
  have h : 0 ≤ ∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
      ∂(Measure.pi fun _ : Fin n => μ) :=
    integral_nonneg (fun z => sq_nonneg _)
  positivity

/-- Real-valued Fubini reduction of the inner pair integral to the full norm integral. -/
lemma integral_rawPairDensity_eq_one (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ)
    (hNorm : IsNormalized μ Ψ) :
    ∫ r1, ∫ r2, (∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
        ∂(Measure.pi fun _ : Fin n => μ)) ∂μ ∂μ = 1 := by
  let μn := Measure.pi fun _ : Fin n => μ
  let μN := Measure.pi fun _ : Fin (n + 2) => μ
  let F : (Fin (n + 2) → X) → ℝ := fun x => ‖Ψ x‖ ^ 2
  let G : ((X × X) × (Fin n → X)) → ℝ :=
    fun p => F (withPair p.1.1 p.1.2 p.2)
  have hFmeas : Measurable F := by
    have h : Measurable (fun x : Fin (n + 2) → X => ‖Ψ x‖) := hMeas.norm
    exact h.pow_const 2
  have hFnonneg : 0 ≤ᵐ[μN] F := ae_of_all _ fun x => sq_nonneg _
  have hFfinite : HasFiniteIntegral F μN := by
    rw [hasFiniteIntegral_iff_ofReal hFnonneg]
    change (∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2) ∂μN) < ∞
    rw [hNorm]
    exact ENNReal.one_lt_top
  have hFInt : Integrable F μN := ⟨hFmeas.aestronglyMeasurable, hFfinite⟩
  have hFintEq : ∫ x, F x ∂μN = 1 := by
    have hconv : ∫ x, F x ∂μN =
        ENNReal.toReal (∫⁻ x : Fin (n + 2) → X,
          ENNReal.ofReal (F x) ∂μN) :=
      integral_eq_lintegral_of_nonneg_ae hFnonneg hFmeas.aestronglyMeasurable
    change ∫ x, ‖Ψ x‖ ^ 2 ∂μN = 1
    rw [hconv]
    change ENNReal.toReal (∫⁻ x : Fin (n + 2) → X,
      ENNReal.ofReal (‖Ψ x‖ ^ 2) ∂μN) = 1
    rw [hNorm, ENNReal.toReal_one]
  have hcompG : G = F ∘ pairConfigEquiv X n := by
    funext p
    rcases p with ⟨⟨r1, r2⟩, z⟩
    simp [G, F, pairConfigEquiv_apply]
  have hmp := pairConfigEquiv_measurePreserving (X := X) μ n
  have hGInt : Integrable G ((μ.prod μ).prod μn) := by
    rw [hcompG]
    exact hmp.integrable_comp_of_integrable hFInt
  have hJInt : Integrable (fun r : X × X => ∫ z : Fin n → X, G (r, z) ∂μn)
      (μ.prod μ) :=
    hGInt.integral_prod_left
  refine ?_
  calc
    ∫ r1, ∫ r2, (∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
        ∂(Measure.pi fun _ : Fin n => μ)) ∂μ ∂μ
        = ∫ r : X × X, (∫ z : Fin n → X, G (r, z) ∂μn) ∂(μ.prod μ) := by
            exact (integral_prod (fun r : X × X =>
              ∫ z : Fin n → X, G (r, z) ∂μn) hJInt).symm
    _ = ∫ p : (X × X) × (Fin n → X), G p
          ∂((μ.prod μ).prod μn) := by
            simpa [Function.uncurry_def] using
              (integral_integral (f := fun (r : X × X) (z : Fin n → X) => G (r, z)) hGInt)
    _ = ∫ x : Fin (n + 2) → X, F x ∂μN := by
            rw [hcompG]
            exact hmp.integral_comp' F
    _ = 1 := hFintEq

/-- Normalization identity in the real-valued Bochner integral form, for any measurable
normalized wavefunction (antisymmetry is not needed for this identity). -/
theorem pairDensity_integral_eq_of_normalized (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ)
    (hNorm : IsNormalized μ Ψ) :
    ∫ r1, ∫ r2, pairDensity μ n Ψ r1 r2 ∂μ ∂μ
      = (orderedPairCount (n + 2) : ℝ) := by
  unfold pairDensity
  calc
    ∫ r1, ∫ r2, (orderedPairCount (n + 2) : ℝ) *
        (∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
          ∂(Measure.pi fun _ : Fin n => μ)) ∂μ ∂μ
        = (orderedPairCount (n + 2) : ℝ) *
            ∫ r1, ∫ r2, (∫ z : Fin n → X, ‖Ψ (withPair r1 r2 z)‖ ^ 2
              ∂(Measure.pi fun _ : Fin n => μ)) ∂μ ∂μ := by
            simp_rw [integral_const_mul]
    _ = (orderedPairCount (n + 2) : ℝ) := by
          rw [integral_rawPairDensity_eq_one μ n Ψ hMeas hNorm, mul_one]

/-- The pair density is the diagonal of the second-order reduced density matrix. -/
theorem twoRDM_diag_eq_pairDensity (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 : X) :
    twoRDM μ n Ψ r1 r2 r1 r2 = (pairDensity μ n Ψ r1 r2 : ℂ) := by
  unfold twoRDM pairDensity
  have hpoint : (fun z : Fin n → X =>
      conj (Ψ (withPair r1 r2 z)) * Ψ (withPair r1 r2 z)) =
      fun z => ((‖Ψ (withPair r1 r2 z)‖ ^ 2 : ℝ) : ℂ) := by
    funext z
    rw [Complex.conj_mul']
    push_cast
    rfl
  rw [hpoint, integral_complex_ofReal]
  push_cast
  ring

end PDEN2


/- ===== verbatim copy: right `Proofs/Main.lean` ===== -/
/-!
# Main normalization theorem and unique-pair form (TH-000259)

`pairDensity_integral_eq_main` is the normalization theorem with the card's antisymmetry
hypothesis present.  `pairDensity_integral_eq_two_mul_uniquePairCount` specializes the
right-hand side to twice the number of unique electron pairs.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace PDEN2

variable {X : Type*} [MeasurableSpace X]

/-- For a normalized, measurable, antisymmetric `N = n + 2` electron wavefunction, the
double spatial integral of the pair density equals `N(N-1)`. -/
theorem pairDensity_integral_eq_main (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hAnti : IsAntisymmetric Ψ)
    (hMeas : Measurable Ψ) (hNorm : IsNormalized μ Ψ) :
    ∫ r1, ∫ r2, pairDensity μ n Ψ r1 r2 ∂μ ∂μ
      = (orderedPairCount (n + 2) : ℝ) :=
  pairDensity_integral_eq_of_normalized μ n Ψ hMeas hNorm

/-- The double integral of the pair density equals twice the number of unique electron
pairs, i.e. twice `N(N-1)/2`. -/
theorem pairDensity_integral_eq_two_mul_uniquePairCount
    (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hAnti : IsAntisymmetric Ψ)
    (hMeas : Measurable Ψ) (hNorm : IsNormalized μ Ψ) :
    ∫ r1, ∫ r2, pairDensity μ n Ψ r1 r2 ∂μ ∂μ
      = 2 * (uniquePairCount (n + 2) : ℝ) := by
  rw [pairDensity_integral_eq_main μ n Ψ hAnti hMeas hNorm]
  exact_mod_cast (uniquePairCount_two_mul (n + 2)).symm

end PDEN2

namespace PDEN2

/-- The spin-suppressed three-dimensional specialization with `X = ℝ × ℝ × ℝ` and
Lebesgue measure.  This is the card's spatial setting; lengths are in bohr in the atomic-unit
convention. -/
theorem pairDensity_integral_eq_spatial3D (n : ℕ)
    (Ψ : (Fin (n + 2) → (ℝ × ℝ × ℝ)) → ℂ)
    (hAnti : IsAntisymmetric Ψ) (hMeas : Measurable Ψ)
    (hNorm : IsNormalized (volume : Measure (ℝ × ℝ × ℝ)) Ψ) :
    ∫ r1, ∫ r2, pairDensity (volume : Measure (ℝ × ℝ × ℝ)) n Ψ r1 r2
        ∂(volume : Measure (ℝ × ℝ × ℝ)) ∂(volume : Measure (ℝ × ℝ × ℝ))
      = (orderedPairCount (n + 2) : ℝ) :=
  pairDensity_integral_eq_of_normalized (volume : Measure (ℝ × ℝ × ℝ)) n Ψ hMeas hNorm

end PDEN2


/- ===== verbatim copy: right `Proofs/Witness.lean` ===== -/
/-!
# A concrete normalized antisymmetric two-electron witness (TH-000259)

Take `X = Fin 4` with counting measure `μ`, so the two-electron space is the finite type
`Fin 2 → Fin 4`.  The wavefunction `witnessPsi` is supported on
`(0,1), (1,0), (2,3), (3,2)` with values `±1/2`; it is normalized and antisymmetric.
Applying the main theorem gives a double pair-density integral of `2 = 2·1`, which shows
that the normalization theorem is non-vacuous and that the pair density is not identically
zero.

取 `X = Fin 4` 与计数测度 `μ`，两电子空间为有限类型 `Fin 2 → Fin 4`。波函数
`witnessPsi` 支撑在 `(0,1), (1,0), (2,3), (3,2)` 上，取值为 `±1/2`；它归一且反对称。
代入主定理得到电子对密度的二重积分为 `2 = 2·1`，表明归一化定理非空，且电子对密度
不恒为零。
-/

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace PDEN2

variable {X : Type*} [MeasurableSpace X]

/-- Product of counting measures over a finite index equals counting measure. -/
lemma pi_count {ι α : Type*} [Fintype ι] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    Measure.pi (fun _ : ι => (Measure.count : Measure α)) = Measure.count := by
  classical
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.count_apply (MeasurableSet.pi Set.countable_univ (fun i _ => hs i))]
  rw [Set.encard_pi_eq_prod_encard]
  have hcount : ∀ i, Measure.count (s i) = ENat.toENNReal ((s i).encard) :=
    fun i => Measure.count_apply (hs i)
  simp_rw [hcount]
  change ENat.toENNRealRingHom (∏ i, (s i).encard) =
    ∏ i, ENat.toENNRealRingHom ((s i).encard)
  exact map_prod ENat.toENNRealRingHom _ Finset.univ

/-- The nonnegative integral against the product counting measure is a finite sum. -/
lemma lintegral_pi_count {ι α : Type*} [Fintype ι] [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (f : (ι → α) → ℝ≥0∞) :
    ∫⁻ x, f x ∂(Measure.pi fun _ : ι => (Measure.count : Measure α)) = ∑' x, f x := by
  rw [pi_count, lintegral_count]

/-- The concrete two-electron wavefunction on `Fin 4` used as a witness. -/
def witnessPsi : (Fin 2 → Fin 4) → ℂ := fun x =>
  if x 0 = 0 ∧ x 1 = 1 then (1 / 2 : ℂ)
  else if x 0 = 1 ∧ x 1 = 0 then (-1 / 2 : ℂ)
  else if x 0 = 2 ∧ x 1 = 3 then (1 / 2 : ℂ)
  else if x 0 = 3 ∧ x 1 = 2 then (-1 / 2 : ℂ)
  else 0

lemma witnessPsi_measurable : Measurable witnessPsi := measurable_of_finite witnessPsi

lemma witnessPsi_antisymmetric : IsAntisymmetric witnessPsi := by
  intro i j x hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  all_goals
    generalize hx0 : x 0 = a
    generalize hx1 : x 1 = b
    fin_cases a <;> fin_cases b <;>
      simp [witnessPsi, Equiv.swap_apply_left, Equiv.swap_apply_right, hx0, hx1] <;>
      norm_num

lemma witnessPsi_real_integral_eq_one :
    ∫ x : Fin 2 → Fin 4, ‖witnessPsi x‖ ^ 2
      ∂(Measure.count : Measure (Fin 2 → Fin 4)) = 1 := by
  rw [integral_count]
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 4))
    (fun x : Fin 2 → Fin 4 => ‖witnessPsi x‖ ^ 2)
    (fun p : Fin 4 × Fin 4 =>
      ‖witnessPsi ((finTwoArrowEquiv (Fin 4)).symm p)‖ ^ 2)]
  · rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_succ, witnessPsi]
    norm_num
  · intro x
    simp only [Equiv.symm_apply_apply]

lemma witnessPsi_normalized :
    IsNormalized (Measure.count : Measure (Fin 4)) witnessPsi := by
  unfold IsNormalized
  rw [pi_count]
  have hInt : Integrable (fun x : Fin 2 → Fin 4 => ‖witnessPsi x‖ ^ 2) Measure.count :=
    Integrable.of_finite
  have hnonneg : 0 ≤ᵐ[Measure.count] (fun x : Fin 2 → Fin 4 => ‖witnessPsi x‖ ^ 2) :=
    ae_of_all _ fun x => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hnonneg]
  rw [witnessPsi_real_integral_eq_one]
  simp

/-- The concrete witness satisfies the main theorem with value `2 = 2·1`. -/
theorem witnessPsi_pairDensity_integral :
    ∫ r1, ∫ r2, pairDensity (Measure.count : Measure (Fin 4)) 0 witnessPsi r1 r2
        ∂(Measure.count : Measure (Fin 4)) ∂(Measure.count : Measure (Fin 4)) = 2 := by
  rw [pairDensity_integral_eq_main (Measure.count : Measure (Fin 4)) 0 witnessPsi
    witnessPsi_antisymmetric witnessPsi_measurable witnessPsi_normalized]
  norm_num [orderedPairCount]

/-- The witness pair density is not identically zero. -/
theorem witnessPsi_pairDensity_integral_ne_zero :
    (∫ r1, ∫ r2, pairDensity (Measure.count : Measure (Fin 4)) 0 witnessPsi r1 r2
        ∂(Measure.count : Measure (Fin 4)) ∂(Measure.count : Measure (Fin 4))) ≠ 0 := by
  rw [witnessPsi_pairDensity_integral]
  norm_num

end PDEN2


/- ===== verbatim copy: right `Statements.lean` ===== -/
/-!
# Card-level statements for TH-000259

`pairDensity_integral_eq` is the primary card-level theorem: for a normalized,
measurable, antisymmetric `N = n + 2` electron wavefunction, the double spatial integral
of the electron pair density is `N(N-1) = orderedPairCount (n+2)`.

The theorem `pairDensityE_integral_eq` (in `Proofs/Measure.lean`) is the corresponding
statement for extended nonnegative integrals, and `twoRDM_diag_eq_pairDensity` identifies
the pair density with the diagonal of the second-order reduced density matrix.
-/

noncomputable section

open MeasureTheory

namespace PDEN2

variable {X : Type*} [MeasurableSpace X]

/-- Card-level normalization theorem: the double spatial integral of the electron pair
density equals the number of ordered electron pairs `N(N-1)`. -/
theorem pairDensity_integral_eq (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hAnti : IsAntisymmetric Ψ)
    (hMeas : Measurable Ψ) (hNorm : IsNormalized μ Ψ) :
    ∫ r1, ∫ r2, pairDensity μ n Ψ r1 r2 ∂μ ∂μ
      = (orderedPairCount (n + 2) : ℝ) :=
  pairDensity_integral_eq_main μ n Ψ hAnti hMeas hNorm

end PDEN2


/- ===== verbatim copy: right `Proofs.lean` ===== -/
/-! # Proof modules for TH-000259 -/


/- ===== verbatim copy: right `Theory.lean` ===== -/
/-!
# Electron Pair Density from the Second-Order Reduced Density Matrix (TH-000259)

This artifact formalizes the Theory Card's pair density for an `N`-electron wavefunction
with spin suppressed.  The one-particle coordinate type `X` and measure `μ` are abstract;
they may be instantiated by `ℝ³` with Lebesgue measure (spin-suppressed) or by a coordinate
space including spin.

Main objects and results:

* `PDEN2.withPair` inserts the two distinguished electron coordinates in the first two
  slots and the remaining `N-2` coordinates afterwards.
* `PDEN2.twoRDM` is the second-order reduced density matrix kernel
  `γ₂(r₁,r₂,r₁',r₂') = N(N-1) ∫ Ψ*(r₁',r₂',z) Ψ(r₁,r₂,z) dz`.
* `PDEN2.pairDensity` is its diagonal `γ₂(r₁,r₂) = N(N-1) ∫ |Ψ(r₁,r₂,z)|² dz`, and
  `PDEN2.twoRDM_diag_eq_pairDensity` proves the diagonal identification.
* `PDEN2.pairDensity_integral_eq` proves
  `∫∫ γ₂(r₁,r₂) dr₁ dr₂ = N(N-1) = orderedPairCount (n+2)` for a normalized, measurable,
  antisymmetric wavefunction.
* `PDEN2.pairDensityE_integral_eq` is the same result as an extended nonnegative integral,
  requiring no extra integrability assumptions beyond normalization.
* `PDEN2.uniquePairCount_two_mul` proves `2 * uniquePairCount N = orderedPairCount N`,
  so the double integral is twice the number of unique pairs.
* `PDEN2.witnessPsi` is an explicit normalized antisymmetric two-electron witness on
  `Fin 4` with counting measure; applying the main theorem gives integral value `2`.

本工件形式化理论卡中忽略自旋的 `N` 电子波函数的电子对密度。单电子坐标类型 `X` 与测度
`μ` 保持抽象；可实例化为带 Lebesgue 测度的 `ℝ³`（忽略自旋），也可实例化为包含自旋的
坐标空间。

主要对象与结果：

* `PDEN2.withPair` 把两个指定电子坐标放在前两个位置，其余 `N-2` 个坐标放在其后。
* `PDEN2.twoRDM` 是二阶约化密度矩阵核
  `γ₂(r₁,r₂,r₁',r₂') = N(N-1) ∫ Ψ*(r₁',r₂',z) Ψ(r₁,r₂,z) dz`。
* `PDEN2.pairDensity` 是它的对角元 `γ₂(r₁,r₂) = N(N-1) ∫ |Ψ(r₁,r₂,z)|² dz`；
  `PDEN2.twoRDM_diag_eq_pairDensity` 证明对角恒等式。
* `PDEN2.pairDensity_integral_eq` 证明：对归一、可测、反对称的波函数，
  `∫∫ γ₂(r₁,r₂) dr₁ dr₂ = N(N-1) = orderedPairCount (n+2)`。
* `PDEN2.pairDensityE_integral_eq` 是同一结果的扩展非负积分版本，除归一化外不需要额外
  可积性假设。
* `PDEN2.uniquePairCount_two_mul` 证明 `2 * uniquePairCount N = orderedPairCount N`，
  因此二重积分等于唯一电子对数的两倍。
* `PDEN2.witnessPsi` 是 `Fin 4` 上带计数测度的显式归一反对称两电子见证；代入主定理得
  积分值 `2`。
-/
