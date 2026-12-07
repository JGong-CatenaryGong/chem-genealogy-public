import ChemLean.Kernel.Thermo
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace GHelm

def temperatureSlice {N : Type*} (potential : ℝ → N → ℝ → ℝ) (control : ℝ) (n : N) :
    ℝ → ℝ := potential control n

theorem quotient_relation {f : ℝ → ℝ} {t d e : ℝ} (ht : t ≠ 0)
    (hd : HasDerivAt f d t) (he : e = f t - t * d) :
    HasDerivAt (fun x => f x / x) (-e / t^2) t := by
  have hh := hd.div (hasDerivAt_id t) ht
  change HasDerivAt (fun x => f x / x) ((d * t - f t * 1) / t ^ 2) t at hh
  rw [he, neg_sub, mul_comm t d]
  simpa only [mul_one] using hh

end GHelm
