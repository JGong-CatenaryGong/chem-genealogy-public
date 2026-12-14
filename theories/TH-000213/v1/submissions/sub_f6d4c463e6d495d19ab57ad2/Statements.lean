/-
  ChemLean — Kato cusp conditions (TH-000213), card-facing statements.
  Kato 尖点条件：面向理论卡的陈述。

  The three channel theorems instantiate the general singular balance without
  assuming that the coalescence value is nonzero.  The primary result packages
  all three, and the unpacked theorem exposes the primitive balance hypotheses
  directly so that no assumption is hidden in the channel structure.

  三个通道定理在不假设重合值非零的情况下实例化一般奇异平衡。主结果合并三者；
  解包定理直接暴露原始平衡假设，确保没有前提隐藏在通道结构中。
-/
import Proofs.Radial

namespace ChemLean.KATO

/-- Electron–nuclear Kato cusp condition for the spherically averaged profile. -/
theorem electronNuclear_cusp (c : CoulombRadialChannel) (Z : ℝ)
    (hc : IsElectronNuclear c Z) :
    deriv c.radialProfile 0 = -Z * c.radialProfile 0 := by
  rcases hc with ⟨hℓ, hμ, hq⟩
  rw [radialDerivative_eq, hℓ, hμ, hq]
  norm_num

/-- Opposite-spin electron–electron Kato cusp condition. -/
theorem oppositeSpin_cusp (c : CoulombRadialChannel) (hc : IsOppositeSpin c) :
    deriv c.radialProfile 0 = (1 / 2 : ℝ) * c.radialProfile 0 := by
  rcases hc with ⟨hℓ, hμ, hq⟩
  rw [radialDerivative_eq, hℓ, hμ, hq]
  norm_num

/-- Parallel-spin rank-one Kato cusp condition, literally evaluated at `r = 0`. -/
theorem parallelSpin_cusp (c : CoulombRadialChannel) (hc : IsParallelSpin c) :
    deriv c.radialProfile 0 = (1 / 4 : ℝ) * c.radialProfile 0 := by
  rcases hc with ⟨hℓ, hμ, hq⟩
  rw [radialDerivative_eq, hℓ, hμ, hq]
  norm_num [div_eq_mul_inv]
  ring

/-- Primary packaged Kato electron–nuclear and electron–electron cusp theorem. -/
theorem kato_cusp_conditions (Z : ℝ)
    (en opposite parallel : CoulombRadialChannel)
    (hen : IsElectronNuclear en Z)
    (hopposite : IsOppositeSpin opposite)
    (hparallel : IsParallelSpin parallel) :
    deriv en.radialProfile 0 = -Z * en.radialProfile 0 ∧
      deriv opposite.radialProfile 0 = (1 / 2 : ℝ) * opposite.radialProfile 0 ∧
      deriv parallel.radialProfile 0 = (1 / 4 : ℝ) * parallel.radialProfile 0 :=
  ⟨electronNuclear_cusp en Z hen,
    oppositeSpin_cusp opposite hopposite,
    parallelSpin_cusp parallel hparallel⟩

/--
Unpacked form with no structure hypotheses: the three premises are precisely
the first singular-coefficient balances for `(ℓ,μ,q) = (0,1,-Z)`, `(0,1/2,1)`
and `(1,1/2,1)`.  No nonzero-value or full directional-differentiability premise
is present.
-/
theorem kato_cusp_conditions_unpacked (Z : ℝ)
    (en opposite parallel : ℝ → ℝ)
    (hen : (1 : ℝ) * deriv en 0 = 1 * (-Z) * en 0)
    (hopposite : (1 : ℝ) * deriv opposite 0 =
      (1 / 2 : ℝ) * 1 * opposite 0)
    (hparallel : (2 : ℝ) * deriv parallel 0 =
      (1 / 2 : ℝ) * 1 * parallel 0) :
    deriv en 0 = -Z * en 0 ∧
      deriv opposite 0 = (1 / 2 : ℝ) * opposite 0 ∧
      deriv parallel 0 = (1 / 4 : ℝ) * parallel 0 := by
  norm_num at hen hopposite hparallel ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end ChemLean.KATO
