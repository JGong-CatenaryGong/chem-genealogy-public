/-
  ChemLean — Imaginary-Time Ground-State Projection (TH-000084), orthonormal series.

  虚时基态投影：正交级数.

  Elementary theory of unconditionally convergent linear combinations `∑' i, f i • v i` over an
  orthonormal family `v` (generic section `OrthoSeries`): square-summability criterion, Parseval's
  identity, expansion coefficients, and the elementary real-exponential identity `exp_sq`.

  Theory Card: TH-000084 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Topology.Algebra.InfiniteSum.Order

open Filter Topology
open scoped Classical

namespace ChemLean.ITSP

noncomputable section

local notation "⟪" x ", " y "⟫" => inner ℂ x y

section OrthoSeries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*} {v : ι → E} {f g : ι → ℂ}

theorem summable_smul_of_orthonormal_sq_summable (hv : Orthonormal ℂ v) {f : ι → ℂ}
    (hf : Summable fun i => ‖f i‖ ^ 2) : Summable fun i => f i • v i := by
  have h := ((hv.orthogonalFamily (𝕜 := ℂ)).summable_iff_norm_sq_summable (G := fun _ => ℂ) f).2 hf
  simpa [LinearIsometry.toSpanSingleton_apply] using h

theorem sq_summable_of_orthonormal_summable_smul (hv : Orthonormal ℂ v) {f : ι → ℂ}
    (hf : Summable fun i => f i • v i) : Summable fun i => ‖f i‖ ^ 2 := by
  have h := ((hv.orthogonalFamily (𝕜 := ℂ)).summable_iff_norm_sq_summable (G := fun _ => ℂ) f).1
    (by simpa [LinearIsometry.toSpanSingleton_apply] using hf)
  simpa using h

theorem tendsto_finsetSum_of_hasSum {α : Type*} {β : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {f : β → α} {a : α} (h : HasSum f a) :
    Tendsto (fun s : Finset β => ∑ i ∈ s, f i) atTop (𝓝 a) := by
  have h' : Tendsto (fun s : Finset β => ∑ i ∈ s, f i)
      (SummationFilter.unconditional β).filter (𝓝 a) := h
  rwa [SummationFilter.unconditional_filter] at h'

theorem norm_tsum_smul_sq (hv : Orthonormal ℂ v) {f : ι → ℂ}
    (hs : Summable fun i => f i • v i) : ‖∑' i, f i • v i‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h2 : Summable fun i => ‖f i‖ ^ 2 := sq_summable_of_orthonormal_summable_smul hv hs
  have key : ∀ s : Finset ι, ‖∑ i ∈ s, f i • v i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
    intro s
    simpa [LinearIsometry.toSpanSingleton_apply] using
      (hv.orthogonalFamily (𝕜 := ℂ)).norm_sum (G := fun _ => ℂ) f s
  have ht := (tendsto_finsetSum_of_hasSum hs.hasSum).norm.pow 2
  have ht2 : Tendsto (fun s : Finset ι => ∑ i ∈ s, ‖f i‖ ^ 2) atTop
      (𝓝 (‖∑' i, f i • v i‖ ^ 2)) := ht.congr' (Eventually.of_forall fun s => key s)
  rw [tendsto_nhds_unique ht2 (tendsto_finsetSum_of_hasSum h2.hasSum)]

omit [CompleteSpace E] in
theorem inner_tsum_smul (hv : Orthonormal ℂ v) {f : ι → ℂ}
    (hs : Summable fun i => f i • v i) [DecidableEq ι] (j : ι) :
    ⟪v j, ∑' i, f i • v i⟫ = f j := by
  have step : ∀ i, ⟪v j, f i • v i⟫ = if i = j then f i else 0 := by
    intro i
    rw [inner_smul_right]
    by_cases hij : i = j
    · subst hij
      simp [hv.1 i]
    · simp [hij, hv.2 (Ne.symm hij)]
  have h := ContinuousLinearMap.map_tsum (innerSL ℂ (v j)) hs
  rw [show ⟪v j, ∑' i, f i • v i⟫ = innerSL ℂ (v j) (∑' i, f i • v i) from rfl,
    ContinuousLinearMap.map_tsum _ hs]
  simp only [innerSL_apply_apply, step]
  rw [tsum_ite_eq j f]

omit [CompleteSpace E] in
theorem tsum_smul_sub (hsf : Summable fun i => f i • v i) (hsg : Summable fun i => g i • v i) :
    (∑' i, f i • v i) - (∑' i, g i • v i) = ∑' i, (f i - g i) • v i := by
  rw [← (hsf.hasSum.sub hsg.hasSum).tsum_eq]
  simp [sub_smul]

omit [CompleteSpace E] in
theorem tsum_smul_add (hsf : Summable fun i => f i • v i) (hsg : Summable fun i => g i • v i) :
    (∑' i, f i • v i) + (∑' i, g i • v i) = ∑' i, (f i + g i) • v i := by
  rw [← (hsf.hasSum.add hsg.hasSum).tsum_eq]
  simp [add_smul]

theorem norm_tsum_smul_sq_le (hv : Orthonormal ℂ v) {f : ι → ℂ} {b : ι → ℝ}
    (hs : Summable fun i => f i • v i) (hb : Summable b) (hle : ∀ i, ‖f i‖ ^ 2 ≤ b i) :
    ‖∑' i, f i • v i‖ ^ 2 ≤ ∑' i, b i := by
  rw [norm_tsum_smul_sq hv hs]
  exact Summable.tsum_le_tsum (f := fun i => ‖f i‖ ^ 2) (g := b) hle
    (sq_summable_of_orthonormal_summable_smul hv hs) hb


end OrthoSeries

/-- `e^{2x} = (e^x)^2`. -/
theorem exp_sq (x : ℝ) : Real.exp x ^ 2 = Real.exp (2 * x) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

end

end ChemLean.ITSP
