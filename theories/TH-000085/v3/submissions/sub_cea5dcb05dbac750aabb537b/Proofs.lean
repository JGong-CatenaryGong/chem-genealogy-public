/-
  Theory TH-000085 — Molecular-Mechanics Force Field (MM, 分子力学力场)
  Proof aggregator and the global-minimization theorem.

  Theory Card (statement_zh): 分子力学把分子视为经典原子体系,原子间以经验
  力场相互作用,总势能(位阻能)为
  V=∑_bonds ½k_r(r−r₀)²+∑_angles ½k_θ(θ−θ₀)²+∑_torsions (V_n/2)[1+cos(nφ−γ)]
  +∑_{i<j}^{nonbonded}[A/r^12−B/r^6+q_iq_j/(4πε₀r)],
  包括谐振键伸缩与键角弯曲项、余弦扭转项,以及仅对力场非键排除规则所允许
  原子对计算的 van der Waals 与静电项。对核坐标极小化 V 即得平衡几何构型
  与位阻能;不显式处理电子自由度。

  This module assembles the per-term inequalities of `Proofs.Terms` into
  the global-minimization theorem `isGlobalMin_stericEnergy`: a geometry
  that simultaneously attains every term's minimum (bonds at reference
  lengths, angles at reference angles, torsions at the phase minimum
  `cos(nφ−γ) = −1`, nonbonded pairs at their Lennard-Jones well depths)
  is a global minimizer of the steric energy, and the steric energy of
  that geometry equals the sum of the per-pair well depths
  `−∑_p B²/(4A)`.  The proof is `Finset`-sum monotonicity over the four
  term classes — not a definitional unfolding.  Together with
  `Proofs.Calculus.isEquilibrium_of_isLocalMin` this captures the card's
  sentence "minimizing V gives an equilibrium geometry and the steric
  energy".  The Coulomb-sign hypothesis `hc` (like-signed charges on
  allowed pairs) is exactly what makes the classical energy bounded
  below; it is recorded in report.json (premise_gaps).

  `isLocalMin_of_forall_le` converts a global minimum into the local
  hypothesis of the equilibrium theorem.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Terms
import Proofs.Calculus

namespace MM

variable {ι : Type*} [DecidableEq ι]

/-- 全局极小给出局部极小（中文）：处处极小当然是局部极小。

A global minimum is a local minimum. -/
theorem isLocalMin_of_forall_le {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (h : ∀ y, f x ≤ f y) : IsLocalMin f x :=
  Filter.Eventually.of_forall h

section
variable [Fintype ι] (ff : ForceField ι) {x : Pos ι}

omit [DecidableEq ι] [Fintype ι] in
/-- 主定理二（全局极小，中文）：若构型 `x` 同时使每一项取到各自的极小——
所有键长处于参考值 `r₀`、所有键角处于参考值 `θ₀`、所有扭转相位处于极小
`cos(nφ−γ) = −1`、所有允许非键对处于 LJ 井底（对势取值 `−B²/(4A)`）——
则 `x` 是位阻能的全局极小点，且位阻能等于井深之和
`−∑_p B²/(4A_p)`。这是卡片「对核坐标极小化 V 即得平衡几何构型与位阻能」
的可解实例形式化：证明由四类项的非负性/下界经有限和单调性完成，非定义
展开。同号电荷假设 `hc` 是经典能量有下界的确切条件（记录于 premise_gaps）。

Primary theorem (global minimum): if the configuration `x` simultaneously
minimizes every term — all bonds at reference lengths `r₀`, all angles at
reference `θ₀`, all torsion phases at the minimum `cos(nφ−γ) = −1`, and
all allowed nonbonded pairs at their Lennard-Jones well depths (pair
energy `−B²/(4A)`) — then `x` is a global minimizer of the steric energy
and the steric energy equals the sum of the well depths `−∑_p B²/(4A_p)`.
This formalizes the card's "minimizing V gives an equilibrium geometry
and the steric energy" in its exactly-solvable instance.  The proof
composes the per-term nonnegativity/lower bounds by finite-sum
monotonicity — not a definitional unfolding.  The like-signed-charge
hypothesis `hc` is exactly what makes the classical energy bounded below
(recorded in premise_gaps). -/
theorem isGlobalMin_stericEnergy (x : Pos ι)
    (hb : ∀ b ∈ ff.bonds, dist (x b.1) (x b.2) = ff.bondR0 b)
    (ha : ∀ a ∈ ff.angles, bondAngle x a = ff.angleT0 a)
    (ht : ∀ t ∈ ff.torsions,
      Real.cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t) = -1)
    (hp : ∀ p ∈ ff.nonbonded,
      nonbondedPairEnergy ff x p = -((ff.ljB p) ^ 2 / (4 * ff.ljA p)))
    (hc : ∀ p ∈ ff.nonbonded, 0 ≤ ff.q p.1 * ff.q p.2) :
    (∀ y : Pos ι, stericEnergy ff x ≤ stericEnergy ff y) ∧
      stericEnergy ff x = -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p)) := by
  -- the value of the steric energy at x
  have hvx : stericEnergy ff x
      = -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p)) := by
    have hbond : bondEnergy ff x = 0 := by
      refine Finset.sum_eq_zero (fun b hb' => ?_)
      exact bondTerm_eq_zero ff x b (hb b hb')
    have hang : angleEnergy ff x = 0 := by
      refine Finset.sum_eq_zero (fun a ha' => ?_)
      exact angleTerm_eq_zero ff x a (ha a ha')
    have htors : torsionEnergy ff x = 0 := by
      refine Finset.sum_eq_zero (fun t ht' => ?_)
      exact torsionTerm_eq_zero ff x t (ht t ht')
    have hnb : nonbondedEnergy ff x
        = -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p)) := by
      rw [nonbondedEnergy, Finset.sum_congr rfl (fun p hp' => hp p hp')]
      exact Finset.sum_neg_distrib (fun p => (ff.ljB p) ^ 2 / (4 * ff.ljA p))
    rw [stericEnergy, hbond, hang, htors, hnb]
    ring
  refine ⟨fun y => ?_, hvx⟩
  -- lower bound for every configuration y
  have h1 := bondEnergy_nonneg ff y
  have h2 := angleEnergy_nonneg ff y
  have h3 := torsionEnergy_nonneg ff y
  have h4 := nonbondedEnergy_ge ff y hc
  rw [hvx]
  simp only [stericEnergy]
  linarith

end

end MM
