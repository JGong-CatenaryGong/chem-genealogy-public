/-
  ChemLean — Exact Kohn–Sham ionization-potential theorem and piecewise linearity
  (TH-000218), card-facing results.

  精确 Kohn–Sham 电离势定理与分段线性：理论卡面向结果。

  `homo_ionization` exposes the exact HOMO/ionization law with its ground-state
  hypotheses.  `energy_affine_of_admissible` exposes the mixed-state affine law.
  `continuousOn_energy_interval` and `continuous_energy` are mathematical
  consequences of that law.  The primary `exact_kohn_sham_package` combines the
  two physical statements with global continuity under the explicit hypothesis
  that every integer interval is admissible.

  `homo_ionization` 以基态存在假设暴露精确 HOMO/电离势定律；
  `energy_affine_of_admissible` 暴露统计混合态仿射律；
  `continuousOn_energy_interval` 与 `continuous_energy` 是该定律的数学推论。
  主定理 `exact_kohn_sham_package` 在“每个整数区间均可容许”的显式假设下，
  合并两条物理陈述与全局连续性。
-/
import Proofs.Continuity

namespace ChemLean.KSIPT

open ChemLean.Kernel

namespace ExactKSModel

/-- Exact Kohn–Sham HOMO ionization-potential theorem.  The two energy equalities
    and positivity of the first ionization energy are kept together. -/
theorem homo_ionization (S : ExactKSModel) {N : ℤ}
    (hN : S.GroundState N) (hNm1 : S.GroundState (N - 1)) :
    -S.homoEnergy N = S.energy ((N - 1 : ℤ) : ℝ) - S.energy (N : ℝ) ∧
      S.energy ((N - 1 : ℤ) : ℝ) - S.energy (N : ℝ) = S.ionizationEnergy N ∧
      0 < S.ionizationEnergy N :=
  ⟨S.homo_energy N hN hNm1,
    S.energy_ionization N hN hNm1,
    S.ionizationEnergy_pos N hN hNm1⟩

/-- The abbreviated exact relation $-\epsilon_{\mathrm{HOMO}}=I$. -/
theorem homo_eq_ionization (S : ExactKSModel) {N : ℤ}
    (hN : S.GroundState N) (hNm1 : S.GroundState (N - 1)) :
    -S.homoEnergy N = S.ionizationEnergy N :=
  (S.homo_energy N hN hNm1).trans (S.energy_ionization N hN hNm1)

/-- The first ionization energy is strictly positive whenever the two required
    ground states exist. -/
theorem ionization_pos (S : ExactKSModel) {N : ℤ}
    (hN : S.GroundState N) (hNm1 : S.GroundState (N - 1)) :
    0 < S.ionizationEnergy N :=
  S.ionizationEnergy_pos N hN hNm1

/--
Primary packaged result.  Under exact interacting/Kohn–Sham ground-state physics
(recorded by `S`) and admissibility of every adjacent integer interval (`h_all`):

1. whenever the `N`- and `(N-1)`-electron ground states exist,
   $-\epsilon_{\mathrm{HOMO}}=E(N-1)-E(N)=I$ and $I>0$;
2. for $0\leq\delta\leq1$, $E(M+\delta)=(1-\delta)E(M)+\delta E(M+1)$;
3. $E$ is continuous on `ℝ`.

The separate theorems above and in `Proofs/Continuity.lean` retain the card's
local ground-state and mixture conditions without requiring `h_all`.
-/
theorem exact_kohn_sham_package (S : ExactKSModel)
    (h_all : ∀ M : ℤ, IntervalAdmissible S M) :
    (∀ N : ℤ, S.GroundState N → S.GroundState (N - 1) →
      -S.homoEnergy N = S.energy ((N - 1 : ℤ) : ℝ) - S.energy (N : ℝ) ∧
        S.energy ((N - 1 : ℤ) : ℝ) - S.energy (N : ℝ) = S.ionizationEnergy N ∧
        0 < S.ionizationEnergy N) ∧
    (∀ (M : ℤ) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
      S.energy ((M : ℝ) + δ) =
        (1 - δ) * S.energy (M : ℝ) + δ * S.energy ((M + 1 : ℤ) : ℝ)) ∧
    Continuous S.energy := by
  refine ⟨?_, ?_, continuous_energy S h_all⟩
  · intro N hN hNm1
    exact homo_ionization S hN hNm1
  · intro M δ hδ0 hδ1
    exact energy_affine_of_admissible S (h_all M) hδ0 hδ1

end ExactKSModel

end ChemLean.KSIPT
