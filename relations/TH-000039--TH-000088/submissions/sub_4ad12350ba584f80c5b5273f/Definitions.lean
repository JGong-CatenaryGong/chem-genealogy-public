/-
  ChemRelation — symbol mapping and bridge premises for the relation between

  * TH-000039 "Stokes Shift" (`StokesShift`), and
  * TH-000088 "Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule" (`TRK`).

  ## What this file defines / 本文件内容

  Symbol mapping (符号映射):

  * `ChemRelation.energyTable` — the TRK energy table at nuclear configuration $q$ is the
    pair of surfaces: level $0$ is `StokesShift.groundSurface`, level $1$ is
    `StokesShift.excitedSurface`;
  * `ChemRelation.electronicGap` — the vertical electronic gap $S_1(q)-S_0(q)$ of the Stokes
    model, i.e. the transition energy $E_1-E_0$ out of level $0$ of the table. The accepted
    `StokesShift.absorptionEnergy`, `StokesShift.emissionEnergy` and `StokesShift.stokesShift`
    are this gap at $q=0$, at $q=1$, and the difference of the two (`*_eq_gap`);
  * `ChemRelation.dipoleWeight_eq` — the accepted `TRK.dipoleWeight` of the table is the
    vertical gap times the squared transition dipole.

  Bridge premises (显式桥前提, Lean 假设):

  * `ChemRelation.trkSaturated` (BP-2L) — at configuration $q$ the electronic two-level
    system of the Stokes model saturates the canonical double commutator; this is the right
    theory's own hypothesis `TRK.CanonicalCommutator` on the two-surface instance;
  * `ChemRelation.bridgePremise` — BP-2L at the absorption ($q=0$) and emission ($q=1$)
    configurations;
  * `ChemRelation.condonDipoleSq` — the excluded point: equal squared transition dipoles at
    the two configurations.

  `ChemRelation.hermitianAtBoth` is the right theory's own basis premise (`TRK.HermitianElements`,
  interface assumption A1), not a bridge premise.

  What is NOT identified / 不作的识别: the nuclear coordinate $q$ of the left model is not the
  electronic coordinate $\hat x$ of the right theory, and the left model has no counterpart of
  $m_e$ or $\hbar$.

  Terminology / 术语: `x q 1 0` is the off-diagonal position matrix element
  $\langle 1|\hat x|0\rangle$ of the right theory at configuration $q$; the text below calls it
  the *transition dipole* for brevity (the two differ by the elementary charge, and only its
  square enters the right theory). 文中的“跃迁偶极”指右端理论的位置矩阵元 $\langle 1|\hat x|0\rangle$
  （与跃迁偶极只差一个元电荷，且右端只用到它的平方）。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

open scoped BigOperators

namespace ChemRelation

/-! ### Symbol mapping: the TRK energy table of the two-surface electronic system -/

/-- **Symbol mapping SM-TABLE.** The TRK energy table at nuclear configuration `q`: level `0`
is the ground-state surface, level `1` the excited-state surface,
$$E_k(q)=\begin{cases}S_0(q),&k=0,\\ S_1(q),&k=1.\end{cases}$$
符号映射：在核构型 `q` 处，TRK 能级表的 0 级是基态曲面、1 级是激发态曲面。 -/
def energyTable (lam e00 : ℝ) (q : ℝ) : Fin 2 → ℝ :=
  fun k => if k = 0 then StokesShift.groundSurface lam q else StokesShift.excitedSurface lam e00 q

/-- The vertical electronic gap $S_1(q)-S_0(q)$ of the Stokes model: the transition energy
$E_1(q)-E_0(q)$ out of level `0` of the table. -/
def electronicGap (lam e00 q : ℝ) : ℝ :=
  StokesShift.verticalGap (StokesShift.groundSurface lam) (StokesShift.excitedSurface lam e00) q

@[simp] theorem energyTable_zero (lam e00 q : ℝ) :
    energyTable lam e00 q 0 = StokesShift.groundSurface lam q := by simp [energyTable]

@[simp] theorem energyTable_one (lam e00 q : ℝ) :
    energyTable lam e00 q 1 = StokesShift.excitedSurface lam e00 q := by simp [energyTable]

theorem energyTable_sub (lam e00 q : ℝ) :
    energyTable lam e00 q 1 - energyTable lam e00 q 0 = electronicGap lam e00 q := by
  simp [energyTable, electronicGap, StokesShift.verticalGap]

/-- Symbol mapping: the accepted absorption energy is the gap at the absorption
configuration $q=0$. -/
theorem absorptionEnergy_eq_gap (lam e00 : ℝ) :
    StokesShift.absorptionEnergy lam e00 = electronicGap lam e00 0 := rfl

/-- Symbol mapping: the accepted emission energy is the gap at the emission configuration
$q=1$. -/
theorem emissionEnergy_eq_gap (lam e00 : ℝ) :
    StokesShift.emissionEnergy lam e00 = electronicGap lam e00 1 := rfl

/-- Symbol mapping: the accepted Stokes shift is the difference of the gaps at the two
configurations. -/
theorem stokesShift_eq_gap (lam e00 : ℝ) :
    StokesShift.stokesShift lam e00 = electronicGap lam e00 0 - electronicGap lam e00 1 := rfl

/-- **Symbol mapping SM-WEIGHT.** The accepted `TRK.dipoleWeight` of the two-surface
electronic system at `q` is the vertical gap times the squared transition dipole; the
diagonal term carries no transition energy.
符号映射：TRK 的 `TRK.dipoleWeight` 等于垂直能隙乘以跃迁偶极的平方。 -/
theorem dipoleWeight_eq (lam e00 q : ℝ) (xq : Fin 2 → Fin 2 → ℝ) :
    TRK.dipoleWeight (energyTable lam e00 q) xq 0 = electronicGap lam e00 q * (xq 1 0) ^ 2 := by
  unfold TRK.dipoleWeight electronicGap StokesShift.verticalGap
  rw [Fin.sum_univ_two]
  simp [energyTable]

/-! ### Bridge premises -/

/-- **Bridge premise BP-2L** (`trkSaturated`): at configuration `q` the electronic two-level
system of the Stokes model saturates the canonical double commutator. This is exactly the
right theory's own hypothesis `TRK.CanonicalCommutator` on the two-surface instance of the
energy table.
桥前提 BP-2L：在构型 `q` 处，Stokes 模型的电子二能级系统使正则双对易子饱和，即右端自己的假设
`TRK.CanonicalCommutator` 作用在双曲面的能级表上。 -/
def trkSaturated (lam e00 me hbarSq : ℝ) (x : ℝ → Fin 2 → Fin 2 → ℝ) (q : ℝ) : Prop :=
  TRK.CanonicalCommutator me hbarSq (energyTable lam e00 q) (x q) 0

/-- **Bridge premise BP-2L at the two configurations**: the two-surface electronic system is
a complete TRK system at the absorption configuration $q=0$ and at the emission
configuration $q=1$.
桥前提 BP-2L：双曲面电子系统在吸收构型 $q=0$ 与发射构型 $q=1$ 处都是完备的 TRK 系统。 -/
def bridgePremise (lam e00 me hbarSq : ℝ) (x : ℝ → Fin 2 → Fin 2 → ℝ) : Prop :=
  trkSaturated lam e00 me hbarSq x 0 ∧ trkSaturated lam e00 me hbarSq x 1

/-- The right theory's own basis premise (interface assumption A1) at the two configurations:
the position matrix is real hermitian. This is the hypothesis of the accepted
`TRK.Card.card_double_commutator`, not a bridge premise. -/
def hermitianAtBoth (x : ℝ → Fin 2 → Fin 2 → ℝ) : Prop :=
  TRK.HermitianElements (x 0) ∧ TRK.HermitianElements (x 1)

/-- **BP-CONDON, the excluded point**: the squared electronic transition dipole is the same at
the absorption and the emission configuration. Only the square enters the right theory's
`TRK.oscillatorStrength`, so this is the form of a configuration-independent (Condon)
transition dipole that the right theory can see.
排除点：吸收构型与发射构型处的跃迁偶极平方相等（Condon 近似在右端理论中的可见形式）。 -/
def condonDipoleSq (x : ℝ → Fin 2 → Fin 2 → ℝ) : Prop := (x 0 1 0) ^ 2 = (x 1 1 0) ^ 2

/-! ### Conclusions -/

/-- What the right theory gives at one saturated configuration `q`: the accepted sum rule
(`TRK.trkSum` is one) and the accepted written-out double commutator equal $\hbar^2/m_e$. -/
def TrkHoldsAt (lam e00 me hbarSq : ℝ) (x : ℝ → Fin 2 → Fin 2 → ℝ) (q : ℝ) : Prop :=
  TRK.trkSum me hbarSq (energyTable lam e00 q) (x q) 0 = 1
  ∧ (∑ k, (x q 0 k * ((energyTable lam e00 q k - energyTable lam e00 q 0) * x q k 0)
          - ((energyTable lam e00 q 0 - energyTable lam e00 q k) * x q 0 k) * x q k 0))
      = hbarSq / me

/-- The conclusion of the main declaration `ChemRelation.Result`.

* both configurations: the accepted TRK sum rule and double commutator hold for the
  two-surface electronic system;
* both transition dipoles are nonzero, and the TRK invariant is "vertical gap times squared
  dipole $=\hbar^2/2m_e$" at both configurations;
* decoding: the accepted Stokes shift and reorganisation energy are recovered from the two
  dipoles, $\Delta E=\frac{\hbar^2}{2m_e}\bigl(|x_{10}(0)|^{-2}-|x_{10}(1)|^{-2}\bigr)$;
* under the card's $\lambda>0$ the two squared dipoles differ, and for $0<\lambda<e_{00}$
  the dipole at the emission configuration is the larger one.

主声明 `ChemRelation.Result` 的结论：两端配置处 TRK 求和定则与双对易子都成立；两个跃迁偶极非零，
TRK 不变量为“垂直能隙 × 偶极平方 = $\hbar^2/2m_e$”；Stokes 位移与重组能可由两个偶极解码；在
$\lambda>0$ 下两个偶极平方不同，且 $0<\lambda<e_{00}$ 时发射构型处的偶极更大。 -/
def CompositionConclusion (lam e00 me hbarSq : ℝ) (x : ℝ → Fin 2 → Fin 2 → ℝ) : Prop :=
  TrkHoldsAt lam e00 me hbarSq x 0
  ∧ TrkHoldsAt lam e00 me hbarSq x 1
  ∧ x 0 1 0 ≠ 0 ∧ x 1 1 0 ≠ 0
  ∧ StokesShift.absorptionEnergy lam e00 * (x 0 1 0) ^ 2 = hbarSq / (2 * me)
  ∧ StokesShift.emissionEnergy lam e00 * (x 1 1 0) ^ 2 = hbarSq / (2 * me)
  ∧ StokesShift.stokesShift lam e00
      = hbarSq / (2 * me) * (1 / (x 0 1 0) ^ 2 - 1 / (x 1 1 0) ^ 2)
  ∧ StokesShift.reorganizationEnergy lam e00
      = hbarSq / (4 * me) * (1 / (x 0 1 0) ^ 2 - 1 / (x 1 1 0) ^ 2)
  ∧ (0 < lam → (x 0 1 0) ^ 2 ≠ (x 1 1 0) ^ 2)
  ∧ (0 < lam → lam < e00 → (x 0 1 0) ^ 2 < (x 1 1 0) ^ 2)

end ChemRelation
