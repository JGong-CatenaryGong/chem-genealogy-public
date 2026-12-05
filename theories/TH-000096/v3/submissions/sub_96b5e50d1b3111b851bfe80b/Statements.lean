/-
  Theory TH-000096 — Fluorescence Phasor Universal Semicircle
  Statements module: the card's assertions as machine-checked theorems.

  Mapping to the theory card:
  * single-exponential phasor formulas `g = 1/(1+(ωτ)²)`,
    `s = ωτ/(1+(ωτ)²)`       → `single_exponential_phasor_on_semicircle`
  * universal semicircle      → `single_exponential_phasor_on_semicircle`
  * nonnegative mixture lies in the convex hull of component phasors
                              → `mixture_phasor_mem_convexHull`
  * consequently lies in the same closed disk
                              → `mixture_phasor_mem_disk`,
                                `mixture_of_single_exponentials_mem_disk`

  理论卡 TH-000096 —— 荧光寿命相量的普适半圆，陈述模块：理论卡断言作为
  机器可检验定理。

  与理论卡的映射：
  * 单指数相量公式 `g = 1/(1+(ωτ)²)`、`s = ωτ/(1+(ωτ)²)`
                              → `single_exponential_phasor_on_semicircle`
  * 普适半圆                  → `single_exponential_phasor_on_semicircle`
  * 非负混合位于各分量相量的凸包
                              → `mixture_phasor_mem_convexHull`
  * 因而位于同一闭圆盘内      → `mixture_phasor_mem_disk`、
                                `mixture_of_single_exponentials_mem_disk`
-/
import Proofs

open Real Set Filter MeasureTheory
open scoped Topology

namespace PHASOR

theorem single_exponential_phasor_eq (I0 τ ω : ℝ) (hI0 : 0 < I0) (hτ : 0 < τ) :
    measuredPhasor I0 τ ω = singlePhasor τ ω := by
  have hg : cosInt I0 τ ω / normInt I0 τ = singleG τ ω := by
    rw [cosInt_formula I0 τ ω hτ, decay_integral I0 τ hτ]
    unfold singleG
    field_simp [hI0.ne', hτ.ne']
  have hs : sinInt I0 τ ω / normInt I0 τ = singleS τ ω := by
    rw [sinInt_formula I0 τ ω hτ, decay_integral I0 τ hτ]
    unfold singleS
    field_simp [hI0.ne', hτ.ne']
  unfold measuredPhasor singlePhasor mkPhasor
  rw [hg, hs]

theorem single_exponential_phasor_on_semicircle (I0 τ ω : ℝ)
    (hI0 : 0 < I0) (hτ : 0 < τ) (hω : 0 ≤ ω) :
    phasorG (measuredPhasor I0 τ ω) = singleG τ ω ∧
      phasorS (measuredPhasor I0 τ ω) = singleS τ ω ∧
      (phasorG (measuredPhasor I0 τ ω) - 1 / 2) ^ 2 +
          (phasorS (measuredPhasor I0 τ ω)) ^ 2 = 1 / 4 ∧
      0 < phasorG (measuredPhasor I0 τ ω) ∧
      phasorG (measuredPhasor I0 τ ω) ≤ 1 ∧
      0 ≤ phasorS (measuredPhasor I0 τ ω) := by
  have hEq := single_exponential_phasor_eq I0 τ ω hI0 hτ
  have hG : phasorG (singlePhasor τ ω) = singleG τ ω := by
    simp [phasorG, singlePhasor, mkPhasor]
  have hS : phasorS (singlePhasor τ ω) = singleS τ ω := by
    simp [phasorS, singlePhasor, mkPhasor]
  rw [hEq]
  refine ⟨hG, hS, ?_, ?_, ?_, ?_⟩
  · rw [hG, hS]
    exact (singlePhasor_semicircle τ ω hτ hω).1
  · rw [hG]
    exact (singlePhasor_semicircle τ ω hτ hω).2.1
  · rw [hG]
    exact (singlePhasor_semicircle τ ω hτ hω).2.2.1
  · rw [hS]
    exact (singlePhasor_semicircle τ ω hτ hω).2.2.2

theorem mixture_phasor_mem_convexHull {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (p : ι → Phasor) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i, w i) = 1) :
    mixturePhasor w p ∈ convexHull ℝ (Set.range p) := by
  unfold mixturePhasor
  exact Finset.centerMass_mem_convexHull (Finset.univ : Finset ι)
    (fun i _ => hw i) (by rw [hsum]; norm_num)
    (fun i _ => Set.mem_range_self i)

theorem mixture_phasor_mem_disk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (p : ι → Phasor) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i, w i) = 1) (hdisk : ∀ i, p i ∈ phasorDisk) :
    mixturePhasor w p ∈ phasorDisk := by
  unfold mixturePhasor
  exact (convex_closedBall semicircleCenter (1 / 2)).centerMass_mem
    (fun i _ => hw i) (by rw [hsum]; norm_num) (fun i _ => hdisk i)

theorem mixture_of_single_exponentials_mem_convexHull {ι : Type*}
    [Fintype ι] [DecidableEq ι] (w τ ω : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i, w i) = 1) :
    mixturePhasor w (fun i => singlePhasor (τ i) (ω i)) ∈
      convexHull ℝ (Set.range fun i => singlePhasor (τ i) (ω i)) :=
  mixture_phasor_mem_convexHull w (fun i => singlePhasor (τ i) (ω i)) hw hsum

theorem mixture_of_single_exponentials_mem_disk {ι : Type*}
    [Fintype ι] [DecidableEq ι] (w τ ω : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : (∑ i, w i) = 1) (hτ : ∀ i, 0 < τ i) (hω : ∀ i, 0 ≤ ω i) :
    mixturePhasor w (fun i => singlePhasor (τ i) (ω i)) ∈ phasorDisk := by
  apply mixture_phasor_mem_disk w (fun i => singlePhasor (τ i) (ω i)) hw hsum
  intro i
  exact singlePhasor_mem_disk (τ i) (ω i) (hτ i) (hω i)

theorem nontriviality_unit_phasor_values :
    measuredPhasor 1 1 1 = singlePhasor 1 1 ∧
      phasorG (singlePhasor 1 1) = 1 / 2 ∧
      phasorS (singlePhasor 1 1) = 1 / 2 := by
  have h := single_exponential_phasor_eq 1 1 1 (by norm_num) (by norm_num)
  refine ⟨h, ?_, ?_⟩ <;>
    simp [phasorG, phasorS, singlePhasor, singleG, singleS, mkPhasor] <;> norm_num

theorem nontriviality_two_point_mixture :
    mixturePhasor (fun _ : Fin 2 => (1 / 2 : ℝ))
        ![singlePhasor 1 0, singlePhasor 1 1] = mkPhasor (3 / 4) (1 / 4) ∧
      (3 / 4 - 1 / 2 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2 < 1 / 4 := by
  constructor
  · unfold mixturePhasor singlePhasor singleG singleS mkPhasor
    simp [Finset.centerMass, Fin.sum_univ_two]
    ext i
    fin_cases i <;> simp <;> norm_num
  · norm_num

end PHASOR
