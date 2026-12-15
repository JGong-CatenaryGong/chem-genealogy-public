import Statements
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete witnesses for TH-000204

The parameter tuple `(k1, km1, kcat, e0, s) = (2, 3, 4, 5, 1)` satisfies all
positivity assumptions and the exact QSSA balance at `[ES] = 10/9`.  The
witnesses below check the numerical content of `K_M = 7/2`, `V_max = 20`,
`v = 40/9`, `v(K_M) = 10`, and `dv/ds = 280/81` at `s = 1`, and instantiate the
bundled main theorem.
-/

namespace MMKIN

noncomputable section

theorem witness_parameters :
    complexNetRate 2 3 4 5 1 (10 / 9) = 0 ∧
    complexConcentration 2 3 4 5 1 = 10 / 9 ∧
    mechanismRate 2 3 4 5 1 = 40 / 9 ∧
    KM 2 3 4 = 7 / 2 ∧
    Vmax 4 5 = 20 := by
  norm_num [complexNetRate, complexConcentration, mechanismRate, mmRate, KM, Vmax]

theorem witness_derivative_value :
    Vmax 4 5 * KM 2 3 4 / (KM 2 3 4 + 1) ^ 2 = 280 / 81 := by
  norm_num [KM, Vmax]

theorem witness_half_value :
    mechanismRate 2 3 4 5 (KM 2 3 4) = 10 := by
  norm_num [mechanismRate, mmRate, KM, Vmax]

theorem witness_instance_exists :
    ∃ k1 km1 kcat e0 s x : ℝ,
      0 < k1 ∧ 0 < km1 ∧ 0 < kcat ∧ 0 < e0 ∧ 0 ≤ s ∧
        complexNetRate k1 km1 kcat e0 s x = 0 := by
  refine ⟨2, 3, 4, 5, 1, 10 / 9, ?_⟩
  norm_num [complexNetRate]

theorem witness_main_instantiation :
    (10 / 9 : ℝ) = complexConcentration 2 3 4 5 1 ∧
    4 * (10 / 9) = mechanismRate 2 3 4 5 1 ∧
    0 < Vmax 4 5 * KM 2 3 4 / (KM 2 3 4 + 1) ^ 2 ∧
    mechanismRate 2 3 4 5 (KM 2 3 4) = Vmax 4 5 / 2 ∧
    Kd 2 3 < KM 2 3 4 := by
  have h := michaelisMenten_rateLaw (k1 := 2) (km1 := 3) (kcat := 4)
    (e0 := 5) (s := 1) (x := 10 / 9) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [complexNetRate])
  rcases h with ⟨hx, hrate, hxnonneg, hxle, hfree, hderiv, hderivpos, hhalf,
    hratio, hatTop, hKadd, hKlt⟩
  exact ⟨hx, hrate, hderivpos, hhalf, hKlt⟩

end

end MMKIN
