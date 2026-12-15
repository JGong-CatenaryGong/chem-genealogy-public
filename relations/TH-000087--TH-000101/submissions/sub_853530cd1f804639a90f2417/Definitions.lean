/-
Bridge layer for the FCPOIS ↔ KKR relation study (TH-000087 vs TH-000101).

The two accepted interfaces are imported read-only (`Proofs.LeftInterface`,
`Proofs.RightInterface`); nothing here redefines or edits their declarations.
This file adds only the bridge vocabulary:

* the two canonical Kramers–Kronig kernels of one Lorentz line, `lorentz` (even,
  dispersive) and `dispersive` (odd, absorptive), together with the shifted and
  the `±a`-symmetric line profiles `lineAbs`, `lineDisp`, `symAbs`, `symDisp`;
* the *vibronic band* `band a N Ωg ω γ`: a finite progression of `N+1` lines at
  the equidistant frequencies `Ωg + vω` whose oscillator strengths are the
  weights `a v`, each line broadened by one common width `γ` and mirrored at
  `-Ωg - vω` so that the response is conjugate symmetric (a real time-domain
  response);
* the Poisson band `poissonBand S N Ωg ω γ`, the case in which the oscillator
  strengths are the left theory's Franck–Condon intensities
  `FCPOIS.fcIntensity S v = e^{-S} S^v / v!`;
* the explicit bridge premise `SymmetricLorentzKKR`: the symmetric unit-strength
  Lorentz pair satisfies the two bare Kramers–Kronig relations of the right
  theory with the stated `2/π` and `-2ω/π` weights.

Notation. `x` is a real angular frequency (right theory), `Ωg` the electronic
origin, `ω` the vibrational quantum, `γ > 0` the homogeneous line width and `S`
the Huang–Rhys factor.  All functions are real valued on the real frequency axis,
which is all that the right theory's `KKR.BareKramersKronig` refers to.

桥接层：只添加桥接词汇，不改动两侧接口的任何声明。`band` 是等间距振电进程的
有限模型（权重 `a v`、共同线宽 `γ`、在 `±(Ωg+vω)` 处镜像以保证共轭对称），
`poissonBand` 是权重取左侧 Franck–Condon 强度 `e^{-S}S^v/v!` 的特例；
`SymmetricLorentzKKR` 是显式桥前提：单位强度的对称 Lorentz 对满足右侧两条
裸 Kramers–Kronig 关系。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

open Filter MeasureTheory intervalIntegral Complex
open scoped BigOperators

namespace ChemRelation

noncomputable section

/-! ## The two Kramers–Kronig kernels of one Lorentz line -/

/-- Even (dispersive) Kramers–Kronig kernel `L(t) = 1/(1+t²)`. -/
def lorentz (t : ℝ) : ℝ := 1 / (1 + t ^ 2)

/-- Odd (absorptive) Kramers–Kronig kernel `D(t) = t/(1+t²)`. -/
def dispersive (t : ℝ) : ℝ := t / (1 + t ^ 2)

@[simp] theorem lorentz_zero : lorentz 0 = 1 := by simp [lorentz]

@[simp] theorem dispersive_zero : dispersive 0 = 0 := by simp [dispersive]

theorem lorentz_neg (t : ℝ) : lorentz (-t) = lorentz t := by
  unfold lorentz
  rw [show (-t) ^ 2 = t ^ 2 by ring]

theorem dispersive_neg (t : ℝ) : dispersive (-t) = -dispersive t := by
  unfold dispersive
  rw [show (-t) ^ 2 = t ^ 2 by ring]
  ring

theorem lorentz_pos (t : ℝ) : 0 < lorentz t := by
  unfold lorentz
  positivity

theorem lorentz_ne_zero (t : ℝ) : lorentz t ≠ 0 := ne_of_gt (lorentz_pos t)

theorem dispersive_eq_zero_iff (t : ℝ) : dispersive t = 0 ↔ t = 0 := by
  unfold dispersive
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (ne_of_gt (by positivity : (0 : ℝ) < 1 + t ^ 2))
  · intro h; exact Or.inl h

/-- The dispersive kernel of a line centred at `a` with width `γ`. -/
def lineAbs (a γ : ℝ) (x : ℝ) : ℝ := lorentz ((x - a) / γ)

/-- The absorptive kernel of a line centred at `a` with width `γ`. -/
def lineDisp (a γ : ℝ) (x : ℝ) : ℝ := dispersive ((x - a) / γ)

/-- The even part of a line pair at `±a`: `(L(x-a)+L(x+a))/2`. -/
def symAbs (a γ : ℝ) (x : ℝ) : ℝ := (lineAbs a γ x + lineAbs (-a) γ x) / 2

/-- The odd part of a line pair at `±a`: `(D(x-a)+D(x+a))/2`. -/
def symDisp (a γ : ℝ) (x : ℝ) : ℝ := (lineDisp a γ x + lineDisp (-a) γ x) / 2

theorem symAbs_neg (a γ x : ℝ) : symAbs a γ (-x) = symAbs a γ x := by
  simp only [symAbs, lineAbs]
  have h1 : ((-x) - a) / γ = -((x + a) / γ) := by ring
  have h2 : ((-x) - (-a)) / γ = -((x - a) / γ) := by ring
  have h3 : (x - (-a)) / γ = (x + a) / γ := by ring
  rw [h1, h2, h3, lorentz_neg, lorentz_neg]
  ring

theorem symDisp_neg (a γ x : ℝ) : symDisp a γ (-x) = -symDisp a γ x := by
  simp only [symDisp, lineDisp]
  have h1 : ((-x) - a) / γ = -((x + a) / γ) := by ring
  have h2 : ((-x) - (-a)) / γ = -((x - a) / γ) := by ring
  have h3 : (x - (-a)) / γ = (x + a) / γ := by ring
  rw [h1, h2, h3, dispersive_neg, dispersive_neg]
  ring

/-! ## The vibronic band -/

/-- Resonance frequency of the `v`-th vibrational line: `Ωg + vω`. -/
def lineFreq (Ωg ω : ℝ) (v : ℕ) : ℝ := Ωg + v * ω

/-- Absorption part of a finite band of weighted symmetric lines. -/
def bandIm (a : ℕ → ℝ) (N : ℕ) (Ωg ω γ : ℝ) (x : ℝ) : ℝ :=
  ∑ v ∈ Finset.range (N + 1), a v * symDisp (lineFreq Ωg ω v) γ x

/-- Dispersion part of a finite band of weighted symmetric lines. -/
def bandRe (a : ℕ → ℝ) (N : ℕ) (Ωg ω γ : ℝ) (x : ℝ) : ℝ :=
  ∑ v ∈ Finset.range (N + 1), a v * symAbs (lineFreq Ωg ω v) γ x

/-- The vibronic band as a susceptibility of the right theory.  Only the values on
the real frequency axis are used by `KKR.BareKramersKronig`; no analyticity in the
upper half-plane is claimed for this composite model. -/
def band (a : ℕ → ℝ) (N : ℕ) (Ωg ω γ : ℝ) : KKR.Susceptibility where
  chi z := (bandRe a N Ωg ω γ z.re : ℂ) + Complex.I * (bandIm a N Ωg ω γ z.re : ℂ)
  chi_re := bandRe a N Ωg ω γ
  chi_im := bandIm a N Ωg ω γ
  chi_ofReal := by
    intro x
    simp

/-- The Poisson band: the left theory's Franck–Condon intensities used as
oscillator strengths of the vibronic progression. -/
def poissonBand (S : ℝ) (N : ℕ) (Ωg ω γ : ℝ) : KKR.Susceptibility :=
  band (FCPOIS.fcIntensity S) N Ωg ω γ

theorem bandRe_neg (a : ℕ → ℝ) (N : ℕ) (Ωg ω γ x : ℝ) :
    bandRe a N Ωg ω γ (-x) = bandRe a N Ωg ω γ x := by
  unfold bandRe
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [symAbs_neg]

theorem bandIm_neg (a : ℕ → ℝ) (N : ℕ) (Ωg ω γ x : ℝ) :
    bandIm a N Ωg ω γ (-x) = -bandIm a N Ωg ω γ x := by
  unfold bandIm
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [symDisp_neg]
  ring

theorem bandEvenDispersion (a : ℕ → ℝ) (N : ℕ) (Ωg ω γ : ℝ) :
    KKR.EvenDispersion (band a N Ωg ω γ) := fun x => bandRe_neg a N Ωg ω γ x

theorem bandOddAbsorption (a : ℕ → ℝ) (N : ℕ) (Ωg ω γ : ℝ) :
    KKR.OddAbsorption (band a N Ωg ω γ) := fun x => bandIm_neg a N Ωg ω γ x

/-- Auxiliary: a finite sum whose only nonzero term is the `0`-th one. -/
theorem sum_range_of_zero_tail {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) {c : M}
    (h0 : f 0 = c) (h : ∀ k, f (k + 1) = 0) : ∑ v ∈ Finset.range (N + 1), f v = c := by
  induction N with
  | zero => simpa using h0
  | succ n ih => rw [Finset.sum_range_succ, ih, h n, add_zero]

/-- At zero displacement (`S = 0`) the Poisson band collapses to the single
symmetric Lorentz line at the electronic origin. -/
theorem bandRe_zero (N : ℕ) (Ωg ω γ : ℝ) :
    bandRe (FCPOIS.fcIntensity 0) N Ωg ω γ = symAbs Ωg γ := by
  funext x
  unfold bandRe
  refine sum_range_of_zero_tail (fun v => FCPOIS.fcIntensity 0 v * symAbs (lineFreq Ωg ω v) γ x) N ?_ ?_
  · simp [lineFreq, FCPOIS.nt_delta_at_zero.1]
  · intro k
    simp [FCPOIS.nt_delta_at_zero.2]

theorem bandIm_zero (N : ℕ) (Ωg ω γ : ℝ) :
    bandIm (FCPOIS.fcIntensity 0) N Ωg ω γ = symDisp Ωg γ := by
  funext x
  unfold bandIm
  refine sum_range_of_zero_tail (fun v => FCPOIS.fcIntensity 0 v * symDisp (lineFreq Ωg ω v) γ x) N ?_ ?_
  · simp [lineFreq, FCPOIS.nt_delta_at_zero.1]
  · intro k
    simp [FCPOIS.nt_delta_at_zero.2]

/-! ## The explicit bridge premise -/

/-- **Bridge premise `BR-LORENTZ-KK`.**  The unit-strength symmetric Lorentz pair
centred at `±a` with width `γ > 0` satisfies the right theory's two bare
Kramers–Kronig relations with the stated weights:

`L_a(ω) = (2/π) PV ∫₀^∞ Ω D_a(Ω)/(Ω² - ω²) dΩ`,
`D_a(ω) = -(2ω/π) PV ∫₀^∞ L_a(Ω)/(Ω² - ω²) dΩ`,

where `L_a = symAbs a γ` and `D_a = symDisp a γ`.  This is the textbook
Kramers–Kronig pair of one Lorentz oscillator; it is recorded as an explicit
hypothesis and is not discharged against the literal `PVEven`/`PVOdd`
truncation convention of the right artifact (see `report.json`, premise gap
`PG-PV`). -/
def SymmetricLorentzKKR : Prop :=
  ∀ a γ : ℝ, 0 < γ →
    (∀ x : ℝ, ∃ v : ℂ,
        KKR.PVEven (symDisp a γ) x v ∧
          (symAbs a γ x : ℂ) = (2 / (Real.pi : ℂ)) * v) ∧
    (∀ x : ℝ, ∃ w : ℂ,
        KKR.PVOdd (symAbs a γ) x w ∧
          (symDisp a γ x : ℂ) = (-(2 * (x : ℂ) / (Real.pi : ℂ))) * w)

end

end ChemRelation