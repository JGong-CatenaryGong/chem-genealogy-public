/-
  Theory TH-000081 — Alternant-Hydrocarbon Orbital Pairing Theorem (ALTPT)
  交替烃轨道配对定理 — 卡片级陈述 / Card-level statements.

  中文（卡片陈述）：设共轭原子分为 A、B 两组，且每条最近邻键都连接 A 与 B。
  在统一 Hückel 模型中，若系数 $c_r$ 满足 $E=\alpha+\lambda\beta$ 的轨道方程，
  则取 $r\in A$ 时 $c'_r=c_r$、$r\in B$ 时 $c'_r=-c_r$，所得系数满足
  $E'=\alpha-\lambda\beta$ 的方程。因此非零 $\lambda$ 能级成对出现为
  $(\alpha+\lambda\beta,\alpha-\lambda\beta)$，$\lambda=0$ 能级与自身配对。
  该定理要求连接图为二部图、位点与键参数统一且重叠为零；含同组内部成键的
  奇元环不适用。

  English (Theory Card): Let the conjugated atoms be partitioned into sets A and B
  such that every nearest-neighbor bond joins A to B. In the uniform Hückel model,
  if coefficients $c_r$ satisfy the orbital equation with $E=\alpha+\lambda\beta$,
  then coefficients $c'_r=c_r$ for $r\in A$ and $c'_r=-c_r$ for $r\in B$ satisfy
  the equation with $E'=\alpha-\lambda\beta$. Hence nonzero $\lambda$ levels occur
  in pairs $(\alpha+\lambda\beta,\alpha-\lambda\beta)$, and any $\lambda=0$ level
  is self-paired. The theorem requires a bipartite connectivity graph, uniform
  site and bond parameters, and zero overlap; odd-membered rings with a bond
  within one subset are excluded.

  This module states the Theory Card in terms of the definitions of
  `Definitions.lean`, with proofs supplied by `Proofs.Basic` and
  `Proofs.Examples`.  The primary declaration is
  `ALTPT.alternant_orbital_pairing`, the coefficient-level pairing statement.
  本模块把 Theory Card 陈述为 `Definitions.lean` 中的定义，证明来自
  `Proofs.Basic` 与 `Proofs.Examples`。主声明为
  `ALTPT.alternant_orbital_pairing`，即系数层面的配对陈述。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

namespace ALTPT

open Matrix

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Coefficient-level pairing (primary statement) -/

/-- **Alternant orbital pairing theorem (card statement, coefficients).**
Let `F` be an alternant framework: the conjugated atoms are partitioned by
`F.side` into A (`side = true`) and B (`side = false`), and every nearest-neighbor
bond joins A to B (`F.bond_cross`).  Let $H(\alpha,\beta)=\alpha\mathbf{1}+\beta A$
be the uniform Hückel matrix with zero overlap.  If the coefficients $c_r$
satisfy the orbital equation at $E=\alpha+\lambda\beta$, and $c'_r=c_r$ on A while
$c'_r=-c_r$ on B, then the coefficients $c'_r$ satisfy the orbital equation at
$E'=\alpha-\lambda\beta$.

This is exactly the Theory Card's coefficient statement; the hypothesis
`hc'` records the sign rule on the two subsets. -/
theorem alternant_orbital_pairing (F : AlternantFramework V) (α β lam : ℝ)
    (c c' : V → ℝ)
    (hc' : ∀ r : V, c' r = if F.side r = true then c r else -c r)
    (hc : huckelMatrix F α β *ᵥ c = (α + lam * β) • c) :
    huckelMatrix F α β *ᵥ c' = (α - lam * β) • c' := by
  have hc'_eq : c' = signMatrix F *ᵥ c := by
    funext r
    rw [hc' r, signMatrix_mulVec_apply]
  rw [hc'_eq]
  exact orbital_pairing F α β lam c hc

/-- **Card statement, converse form.**  Under the same sign rule, the paired
orbital equation at $E'=\alpha-\lambda\beta$ holds if and only if the original
equation at $E=\alpha+\lambda\beta$ holds.  Because the sign reversal is an
involution, the coefficient spaces at the two energies are in bijection. -/
theorem alternant_orbital_pairing_iff (F : AlternantFramework V) (α β lam : ℝ)
    (c c' : V → ℝ)
    (hc' : ∀ r : V, c' r = if F.side r = true then c r else -c r) :
    (huckelMatrix F α β *ᵥ c = (α + lam * β) • c) ↔
      (huckelMatrix F α β *ᵥ c' = (α - lam * β) • c') := by
  have hc'_eq : c' = signMatrix F *ᵥ c := by
    funext r
    rw [hc' r, signMatrix_mulVec_apply]
  rw [hc'_eq]
  exact orbital_pairing_iff F α β lam c

/-! ### Spectral-level pairing -/

/-- **Card statement, spectral form.**  If $E=\alpha+\lambda\beta$ is a $\pi$
orbital energy (a root of the zero-overlap secular determinant), then so is
$E'=\alpha-\lambda\beta$, and conversely.  Nonzero $\lambda$ levels therefore
occur in pairs symmetric about $\alpha$. -/
theorem alternant_piEnergy_pairing (F : AlternantFramework V) (α β lam : ℝ) :
    IsPiEnergy F α β (α + lam * β) ↔ IsPiEnergy F α β (α - lam * β) :=
  piEnergy_pairing F α β lam

/-- **Card statement, determinant form.**  The secular determinants at the two
paired energies are related by
$\det(H-(\alpha-\lambda\beta)\mathbf{1})
 =(-1)^{|V|}\det(H-(\alpha+\lambda\beta)\mathbf{1})$,
so their zero sets coincide. -/
theorem alternant_spectral_determinant_reflection (F : AlternantFramework V)
    (α β lam : ℝ) :
    secDet (huckelMatrix F α β) (α - lam * β)
      = (-1 : ℝ) ^ Fintype.card V * secDet (huckelMatrix F α β) (α + lam * β) :=
  secDet_reflection F α β lam

/-- **Card statement, pairing dichotomy.**  If $\lambda=0$ the level is
self-paired, $\alpha+0\cdot\beta=\alpha-0\cdot\beta$.  If $\lambda\ne0$ and
$\beta\ne0$, the two levels of the pair are distinct:
$\alpha+\lambda\beta\ne\alpha-\lambda\beta$. -/
theorem alternant_lambda_pairing_dichotomy (F : AlternantFramework V) (α β lam : ℝ) :
    (lam = 0 → α + lam * β = α - lam * β) ∧
      (lam ≠ 0 → β ≠ 0 → α + lam * β ≠ α - lam * β) := by
  constructor
  · intro h
    simp [h]
  · intro hlam hβ
    exact paired_levels_ne F α β lam (mul_ne_zero hlam hβ)

/-- **Card statement, nonzero paired levels are distinct.**  A nonzero
$\lambda$ and nonzero bond integral give two different paired levels. -/
theorem alternant_nonzero_levels_distinct (F : AlternantFramework V) (α β lam : ℝ)
    (hlam : lam ≠ 0) (hβ : β ≠ 0) :
    α + lam * β ≠ α - lam * β :=
  paired_levels_ne F α β lam (mul_ne_zero hlam hβ)

/-- **Card statement, $\lambda=0$ levels are self-paired.**  The level
$E=\alpha$ is fixed by the reflection $E\mapsto2\alpha-E$, i.e.
$\alpha+0\cdot\beta=\alpha-0\cdot\beta$. -/
theorem alternant_zero_level_self_paired (F : AlternantFramework V) (α β : ℝ) :
    α + 0 * β = α - 0 * β := by
  ring

/-! ### Consistency with the two presentations of the model -/

/-- **Card statement, uniform parameters and zero overlap.**  The Hückel matrix
is exactly $H=\alpha\mathbf{1}+\beta A$, where $A$ is the bond adjacency matrix,
so the site energy $\alpha$ is uniform over all atoms, the bond integral $\beta$
is uniform over all bonds, and the overlap matrix is the identity. -/
theorem alternant_uniform_model (F : AlternantFramework V) (α β : ℝ) :
    huckelMatrix F α β = α • (1 : Matrix V V ℝ) + β • bondAdjacency F :=
  huckelMatrix_eq_alpha_one_add_beta_bondAdjacency F α β

/-- **Card statement, bipartite connectivity.**  The bond sign matrix $D$ is
the identity on the diagonal up to a sign and reverses every bond:
$D\,H(\alpha,\beta)\,D=H(\alpha,-\beta)$.  This is the structural content of
"every bond joins A to B". -/
theorem alternant_sign_conjugation (F : AlternantFramework V) (α β : ℝ) :
    signMatrix F * huckelMatrix F α β * signMatrix F = huckelMatrix F α (-β) :=
  hconj F α β

/-! ### Scope checks tied to the card's exclusions -/

/-- **Odd-membered rings are excluded.**  The cyclopropenyl bond graph admits no
alternant bipartition, so the theorem's hypothesis cannot be met for that ring.
This is the card's exclusion of odd-membered rings with a bond inside one
subset, stated for the three-membered ring. -/
theorem alternant_odd_ring_excluded :
    ¬ ∃ side : Fin 3 → Bool, ∀ i j : Fin 3, cyclopropenylBond i j → side i ≠ side j :=
  cyclopropenyl_not_bipartite

/-- **The pairing conclusion fails without bipartiteness.**  In the bare Hückel
model of cyclopropenyl ($\alpha=0$, $\beta=1$), the level $2$ is a secular root
but the reflected level $-2$ is not, so the card's bipartite hypothesis is
essential and the theorem is not vacuous. -/
theorem alternant_pairing_fails_outside_scope :
    IsSecularRoot (cyclopropenylHamiltonian 0 1) (0 + 2 * 1) ∧
      ¬ IsSecularRoot (cyclopropenylHamiltonian 0 1) (0 - 2 * 1) :=
  cyclopropenyl_pairing_fails

end

end ALTPT
