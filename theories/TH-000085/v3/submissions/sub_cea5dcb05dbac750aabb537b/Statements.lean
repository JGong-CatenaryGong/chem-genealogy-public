/-
  Theory TH-000085 — Molecular-Mechanics Force Field (MM, 分子力学力场)
  Statements module: the card-level bundled result and concrete
  non-triviality witnesses.

  Theory Card (statement_zh): 分子力学把分子视为经典原子体系,原子间以经验
  力场相互作用,总势能(位阻能)为
  V=∑_bonds ½k_r(r−r₀)²+∑_angles ½k_θ(θ−θ₀)²+∑_torsions (V_n/2)[1+cos(nφ−γ)]
  +∑_{i<j}^{nonbonded}[A/r^12−B/r^6+q_iq_j/(4πε₀r)],
  包括谐振键伸缩与键角弯曲项、余弦扭转项,以及仅对力场非键排除规则所允许
  原子对计算的 van der Waals 与静电项。对核坐标极小化 V 即得平衡几何构型
  与位阻能;不显式处理电子自由度。

  Results:
  * `minimization_gives_equilibrium_geometry` — the card's sentence as a
    bundled theorem: a configuration minimizing every term of `V` is a
    global minimizer, its steric energy is the sum of the well depths,
    and (under coordinate-slice differentiability) it is an equilibrium
    geometry;
  * concrete non-triviality witnesses in `MM.Examples`:
    - a two-atom model (one bond + one allowed nonbonded pair) whose
      reference geometry is a global minimizer with steric energy
      exactly `−1`, whose coordinate slices are provably differentiable,
      and which is therefore an equilibrium geometry — discharging the
      differentiability hypotheses of the equilibrium theorem;
    - an exclusion witness: the same molecule with the pair excluded has
      steric energy `0 ≠ −1`, i.e. the nonbonded exclusion rule changes
      the energy exactly as the card states;
    - a four-atom model with all four term classes (bonds, angle,
      torsion, allowed nonbonded pair) simultaneously minimized — a
      global minimizer with steric energy exactly `−1/27`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace MM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- 卡片主句的捆绑定理（中文）：对核坐标极小化 V 即得平衡几何构型与
位阻能。形式化为：若构型 `x` 使每一项取到各自极小（键长处于 `r₀`、键角
处于 `θ₀`、扭转相位处于 `cos(nφ−γ) = −1`、允许非键对处于 LJ 井底
`−B²/(4A)`，且允许对电荷同号），则 (i) `x` 是位阻能的全局极小点，(ii)
位阻能等于井深之和 `−∑_p B²/(4A_p)`，(iii) 在坐标切片可导时 `x` 是平衡
几何构型（全部坐标导数为零）。

The card's sentence as a bundled theorem: minimizing `V` with respect to
the nuclear coordinates gives an equilibrium geometry and the steric
energy.  Formalized: if `x` simultaneously minimizes every term (bonds at
`r₀`, angles at `θ₀`, torsion phases at `cos(nφ−γ) = −1`, allowed
nonbonded pairs at the Lennard-Jones well depths `−B²/(4A)`, with
like-signed charges on allowed pairs), then (i) `x` is a global minimizer
of the steric energy, (ii) the steric energy equals the sum of the well
depths `−∑_p B²/(4A_p)`, and (iii) under coordinate-slice
differentiability `x` is an equilibrium geometry (all coordinate
derivatives vanish). -/
theorem minimization_gives_equilibrium_geometry (ff : ForceField ι) (x : Pos ι)
    (hb : ∀ b ∈ ff.bonds, dist (x b.1) (x b.2) = ff.bondR0 b)
    (ha : ∀ a ∈ ff.angles, bondAngle x a = ff.angleT0 a)
    (ht : ∀ t ∈ ff.torsions,
      Real.cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t) = -1)
    (hp : ∀ p ∈ ff.nonbonded,
      nonbondedPairEnergy ff x p = -((ff.ljB p) ^ 2 / (4 * ff.ljA p)))
    (hc : ∀ p ∈ ff.nonbonded, 0 ≤ ff.q p.1 * ff.q p.2)
    (hd : ∀ (i : ι) (c : Fin 3),
      DifferentiableAt ℝ (fun t => stericEnergy ff (updateCoord x i c t)) ((x i) c)) :
    (∀ y : Pos ι, stericEnergy ff x ≤ stericEnergy ff y)
      ∧ stericEnergy ff x = -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p))
      ∧ IsEquilibriumGeometry ff x := by
  obtain ⟨h1, h2⟩ := isGlobalMin_stericEnergy ff x hb ha ht hp hc
  exact ⟨h1, h2, isEquilibrium_of_isLocalMin ff (isLocalMin_of_forall_le h1) hd⟩

namespace Examples

/-! ## A two-atom witness: bond + allowed nonbonded pair -/

/-- 双原子 witness 模型（中文）：一根键 `(0, 1)`（`k_r = r₀ = 1`），一个
允许非键对 `(0, 1)`（`A = 1, B = 2`），电荷为零，`ε₀ = 1`；键角与扭转
集合为空。

Two-atom witness model: one bond `(0, 1)` with `k_r = r₀ = 1`, one
allowed nonbonded pair `(0, 1)` with `A = 1, B = 2`, zero charges,
`ε₀ = 1`; empty angle and torsion sets. -/
noncomputable def ff2 : ForceField (Fin 2) where
  bonds := {(0, 1)}
  angles := ∅
  torsions := ∅
  nonbonded := {(0, 1)}
  bondK _ := 1
  bondR0 _ := 1
  angleK _ := 1
  angleT0 _ := 1
  Vn _ := 2
  period _ := 2
  phase _ := 0
  ljA _ := 1
  ljB _ := 2
  q _ := 0
  epsilon0 := 1
  bondK_pos := by intro _; norm_num
  angleK_pos := by intro _; norm_num
  Vn_nonneg := by intro _; norm_num
  ljA_pos := by intro _; norm_num
  ljB_nonneg := by intro _; norm_num
  epsilon0_pos := by norm_num

/-- Witness geometry: atom 0 at the origin, atom 1 one unit away. -/
def x2 : Pos (Fin 2) := fun i => if i = 0 then vec3 0 0 0 else vec3 1 0 0

@[simp] theorem x2_0 : x2 0 = vec3 0 0 0 := by simp [x2]
@[simp] theorem x2_1 : x2 1 = vec3 1 0 0 := by simp [x2]

/-- 两 witness 原子距离为 1（即处于参考键长）。

The witness bond distance is `1`, the reference bond length. -/
theorem x2_dist : dist (x2 0) (x2 1) = 1 := by
  rw [x2_0, x2_1, dist_vec_eq_sqrt]
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- witness 两原子不重合（中文）。The two witness atoms are distinct. -/
theorem x2_ne : vec3 0 0 0 ≠ vec3 1 0 0 := by
  intro h
  have h0 := congrArg (fun w : Vec => w 0) h
  simp at h0

/-- witness 的非键对能量在参考几何取井底值（中文）：`1/1^12 − 2/1^6 + 0
= −1 = −B²/(4A)`。

The witness nonbonded pair energy at the reference geometry attains its
well depth: `1/1^12 − 2/1^6 + 0 = −1 = −B²/(4A)`. -/
theorem twoAtom_pairEnergy :
    nonbondedPairEnergy ff2 x2 (0, 1) = -((ff2.ljB (0, 1)) ^ 2 / (4 * ff2.ljA (0, 1))) := by
  simp only [nonbondedPairEnergy, ljPairEnergy, coulombPairEnergy, x2_dist]
  simp only [ff2]
  norm_num

/-- 双原子 witness 的位阻能恰为 `−1`（中文）：键项为零（在参考键长），
非键对处于 LJ 井底 `−1`。

The steric energy of the two-atom witness is exactly `−1`: the bond term
vanishes at the reference length and the nonbonded pair sits at its
Lennard-Jones well depth `−1`. -/
theorem twoAtom_stericEnergy : stericEnergy ff2 x2 = -1 := by
  simp only [stericEnergy, bondEnergy, angleEnergy, torsionEnergy, nonbondedEnergy, ff2,
    Finset.sum_empty, Finset.sum_singleton, bondTerm, nonbondedPairEnergy, ljPairEnergy,
    coulombPairEnergy, x2_dist]
  norm_num

/-- 双原子 witness 是全局极小（中文）：由主定理二（键处于参考键长、允许
对处于井底、同号电荷）。

The two-atom witness is a global minimizer, by the global-minimum theorem
(bond at the reference length, the allowed pair at its well depth,
like-signed charges). -/
theorem twoAtom_isGlobalMin : ∀ y : Pos (Fin 2), stericEnergy ff2 x2 ≤ stericEnergy ff2 y :=
  (isGlobalMin_stericEnergy ff2 x2
    (fun b hb => by
      rcases Finset.mem_singleton.mp hb with rfl
      rw [x2_dist]
      rfl)
    (fun a ha => absurd ha (Finset.notMem_empty a))
    (fun t ht => absurd ht (Finset.notMem_empty t))
    (fun p hp => by
      rcases Finset.mem_singleton.mp hp with rfl
      exact twoAtom_pairEnergy)
    (fun p hp => by
      rcases Finset.mem_singleton.mp hp with rfl
      simp only [ff2]
      norm_num)).1

/-- witness 对势型函数在 `r ≠ 0` 处可导（中文）：
`r ↦ ½(r − r₀)² + A/r^12 − B/r^6` 在 witness 数值下的光滑性。

The witness pair-energy profile is differentiable away from `r = 0`. -/
theorem differentiableAt_pairF {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ
      (fun r : ℝ => 1 / 2 * (1:ℝ) * (r - 1) ^ 2 + 1 / r ^ 12 - 2 / r ^ 6) r := by
  have hpow12 : DifferentiableAt ℝ (fun r : ℝ => r ^ 12) r := differentiableAt_id.pow 12
  have hpow6 : DifferentiableAt ℝ (fun r : ℝ => r ^ 6) r := differentiableAt_id.pow 6
  have hden12 : (fun r : ℝ => r ^ 12) r ≠ 0 := pow_ne_zero 12 hr
  have hden6 : (fun r : ℝ => r ^ 6) r ≠ 0 := pow_ne_zero 6 hr
  have h1 : DifferentiableAt ℝ (fun r : ℝ => 1 / r ^ 12) r :=
    DifferentiableAt.div (differentiableAt_const 1) hpow12 hden12
  have h2 : DifferentiableAt ℝ (fun r : ℝ => 2 / r ^ 6) r :=
    DifferentiableAt.div (differentiableAt_const 2) hpow6 hden6
  refine (DifferentiableAt.add ?_ h1).sub h2
  exact (differentiableAt_const ((1:ℝ) / 2 * 1)).mul
    (DifferentiableAt.fun_pow (differentiableAt_id.sub (differentiableAt_const 1)) 2)

/-- 双原子 witness 的坐标切片可导（中文）：对每个原子 `i` 与坐标 `c`，
切片 `t ↦ V(updateCoord x2 i c t)` 在 `(x2 i) c` 处可导——距离函数在
两原子不重合处光滑（`differentiableAt_dist_updateVec`），对势型函数在
`r ≠ 0` 处光滑（`differentiableAt_pairF`）。这就卸下了平衡定理的全部
可导性假设。

Every coordinate slice of the two-atom witness is differentiable: for
each atom `i` and coordinate `c`, the slice
`t ↦ V(updateCoord x2 i c t)` is differentiable at `(x2 i) c` — the
distance is smooth away from coincident atoms
(`differentiableAt_dist_updateVec`) and the pair profile is smooth away
from `r = 0` (`differentiableAt_pairF`).  This discharges every
differentiability hypothesis of the equilibrium theorem. -/
theorem twoAtom_differentiable (i : Fin 2) (c : Fin 3) :
    DifferentiableAt ℝ (fun t => stericEnergy ff2 (updateCoord x2 i c t)) ((x2 i) c) := by
  -- the slice is the pair profile applied to the distance slice
  have hF : ∀ (y : Pos (Fin 2)), stericEnergy ff2 y
      = 1 / 2 * (1:ℝ) * (dist (y 0) (y 1) - 1) ^ 2
        + 1 / dist (y 0) (y 1) ^ 12 - 2 / dist (y 0) (y 1) ^ 6 := by
    intro y
    simp only [stericEnergy, bondEnergy, angleEnergy, torsionEnergy, nonbondedEnergy,
      bondTerm, nonbondedPairEnergy, ljPairEnergy, coulombPairEnergy]
    simp only [ff2]
    norm_num
    ring
  by_cases hi : i = 0
  · -- atom 0 moves
    subst hi
    have hslice : DifferentiableAt ℝ
        (fun t : ℝ => dist (updateVec (x2 0) c t) (x2 1)) ((x2 0) c) :=
      differentiableAt_dist_updateVec (show x2 0 ≠ x2 1 by rw [x2_0, x2_1]; exact x2_ne)
    have hr0 : dist (updateVec (x2 0) c ((x2 0) c)) (x2 1) ≠ 0 := by
      rw [updateVec_at_own, x2_dist]
      norm_num
    have hprof : DifferentiableAt ℝ
        (fun r : ℝ => 1 / 2 * (1:ℝ) * (r - 1) ^ 2 + 1 / r ^ 12 - 2 / r ^ 6)
        (dist (updateVec (x2 0) c ((x2 0) c)) (x2 1)) :=
      differentiableAt_pairF hr0
    have hsplit : (fun t : ℝ => stericEnergy ff2 (updateCoord x2 0 c t))
        = (fun r : ℝ => 1 / 2 * (1:ℝ) * (r - 1) ^ 2 + 1 / r ^ 12 - 2 / r ^ 6)
          ∘ (fun t : ℝ => dist (updateVec (x2 0) c t) (x2 1)) := by
      funext t
      simp only [Function.comp_apply, hF, updateCoord_apply_self,
        updateCoord_apply_of_ne x2 0 1 c t (by decide)]
    rw [hsplit]
    exact DifferentiableAt.comp (𝕜 := ℝ) ((x2 0) c) hprof hslice
  · -- atom 1 moves; use dist_comm to bring the moving atom to the first slot
    have hval : (i : ℕ) = 1 := by
      have hne : i.val ≠ 0 := fun hz => hi (Fin.ext hz)
      have hlt := i.isLt
      omega
    have hi1 : i = 1 := Fin.val_inj.mp hval
    subst hi1
    have hslice : DifferentiableAt ℝ
        (fun t : ℝ => dist (updateVec (x2 1) c t) (x2 0)) ((x2 1) c) :=
      differentiableAt_dist_updateVec
        (show x2 1 ≠ x2 0 by rw [x2_1, x2_0]; exact Ne.symm x2_ne)
    have hr0 : dist (updateVec (x2 1) c ((x2 1) c)) (x2 0) ≠ 0 := by
      rw [updateVec_at_own, dist_comm, x2_dist]
      norm_num
    have hprof : DifferentiableAt ℝ
        (fun r : ℝ => 1 / 2 * (1:ℝ) * (r - 1) ^ 2 + 1 / r ^ 12 - 2 / r ^ 6)
        (dist (updateVec (x2 1) c ((x2 1) c)) (x2 0)) :=
      differentiableAt_pairF hr0
    have hsplit : (fun t : ℝ => stericEnergy ff2 (updateCoord x2 1 c t))
        = (fun r : ℝ => 1 / 2 * (1:ℝ) * (r - 1) ^ 2 + 1 / r ^ 12 - 2 / r ^ 6)
          ∘ (fun t : ℝ => dist (updateVec (x2 1) c t) (x2 0)) := by
      funext t
      simp only [Function.comp_apply, hF, updateCoord_apply_self,
        updateCoord_apply_of_ne x2 1 0 c t (by decide), dist_comm]
    rw [hsplit]
    exact DifferentiableAt.comp (𝕜 := ℝ) ((x2 1) c) hprof hslice

/-- 双原子 witness 是平衡几何构型（中文）：由平衡定理——局部极小（来自
全局极小）+ 坐标切片可导（上面已证）。这闭合了卡片句「对核坐标极小化 V
即得平衡几何构型」：witness 的极小点确实是平衡构型。

The two-atom witness is an equilibrium geometry, by the equilibrium
theorem: it is a local minimum (from the global minimum) and its
coordinate slices are differentiable (proved above).  This closes the
card's sentence "minimizing V gives an equilibrium geometry": the
witness's minimizer is genuinely an equilibrium configuration. -/
theorem twoAtom_isEquilibrium : IsEquilibriumGeometry ff2 x2 :=
  isEquilibrium_of_isLocalMin ff2 (isLocalMin_of_forall_le twoAtom_isGlobalMin)
    twoAtom_differentiable

/-! ## The exclusion rule changes the energy -/

/-- 排除 witness（中文）：同一分子但把唯一非键对排除——即力场的非键排除
规则把它从允许集中移除。

The exclusion witness: the same molecule with its only nonbonded pair
excluded — the force field's nonbonded exclusion rule removes it from
the allowed set. -/
noncomputable def ff2x : ForceField (Fin 2) := {ff2 with nonbonded := ∅}

/-- 排除后非键能量为零（中文）：仅对允许对求和，被排除对不贡献。

The nonbonded energy vanishes after exclusion: the sum runs only over
allowed pairs, and the excluded pair contributes nothing. -/
theorem exclusion_nonbonded_zero : nonbondedEnergy ff2x x2 = 0 :=
  nonbondedEnergy_empty ff2x x2 rfl

/-- 排除规则改变能量（中文）：同一几何下，`V(排除后) = 0 ≠ −1 = V(排除前)`
——卡片「仅对非键排除规则所允许原子对计算」非平凡成立。

The exclusion rule changes the energy: at the same geometry,
`V(after exclusion) = 0 ≠ −1 = V(before exclusion)` — the card's
"counted only for pairs allowed by the exclusion rules" holds
non-trivially. -/
theorem exclusion_changes : stericEnergy ff2x x2 ≠ stericEnergy ff2 x2 := by
  have h : stericEnergy ff2x x2 = 0 := by
    simp only [stericEnergy, bondEnergy, angleEnergy, torsionEnergy, nonbondedEnergy, ff2x,
      Finset.sum_empty, Finset.sum_singleton, bondTerm, x2_dist, ff2]
    norm_num
  rw [h, twoAtom_stericEnergy]
  norm_num

/-! ## A four-atom witness: all four term classes minimized simultaneously -/

/-- 四原子 witness 力场（中文）：三根键（`k_r = 3, r₀ = 1`）、一个键角
（`k_θ = 2, θ₀ = π/2`）、一个扭转（`V_n = 2, n = 2, γ = 0`）、一个允许
非键对 `(0, 3)`（`A = 27, B = 2`，其 LJ 井底距离为 `(2A/B)^{1/6} = √3`），
电荷为零，`ε₀ = 1`。

Four-atom witness force field: three bonds (`k_r = 3, r₀ = 1`), one bond
angle (`k_θ = 2, θ₀ = π/2`), one torsion (`V_n = 2, n = 2, γ = 0`), and
one allowed nonbonded pair `(0, 3)` (`A = 27, B = 2`, whose Lennard-Jones
well sits at `(2A/B)^{1/6} = √3`), zero charges, `ε₀ = 1`. -/
noncomputable def ff4 : ForceField (Fin 4) where
  bonds := {(0, 1), (1, 2), (2, 3)}
  angles := {(0, 1, 2)}
  torsions := {(0, 1, 2, 3)}
  nonbonded := {(0, 3)}
  bondK _ := 3
  bondR0 _ := 1
  angleK _ := 2
  angleT0 _ := Real.pi / 2
  Vn _ := 2
  period _ := 2
  phase _ := 0
  ljA _ := 27
  ljB _ := 2
  q _ := 0
  epsilon0 := 1
  bondK_pos := by intro _; norm_num
  angleK_pos := by intro _; norm_num
  Vn_nonneg := by intro _; norm_num
  ljA_pos := by intro _; norm_num
  ljB_nonneg := by intro _; norm_num
  epsilon0_pos := by norm_num

/-- Witness geometry: a right-angle kink followed by a perpendicular step,
    so that every bond vector has unit length, the bond angle is `π/2`,
    and the two torsion-plane normals are orthogonal. -/
def x4 : Pos (Fin 4) := fun i =>
  if i = 0 then vec3 0 0 0 else if i = 1 then vec3 1 0 0 else if i = 2 then vec3 1 1 0
    else vec3 1 1 1

@[simp] theorem x4_0 : x4 0 = vec3 0 0 0 := by simp [x4]
@[simp] theorem x4_1 : x4 1 = vec3 1 0 0 := by simp [x4]
@[simp] theorem x4_2 : x4 2 = vec3 1 1 0 := by simp [x4]
@[simp] theorem x4_3 : x4 3 = vec3 1 1 1 := by simp [x4]

theorem x4_d01 : dist (x4 0) (x4 1) = 1 := by
  rw [x4_0, x4_1, dist_vec_eq_sqrt]
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem x4_d12 : dist (x4 1) (x4 2) = 1 := by
  rw [x4_1, x4_2, dist_vec_eq_sqrt]
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem x4_d23 : dist (x4 2) (x4 3) = 1 := by
  rw [x4_2, x4_3, dist_vec_eq_sqrt]
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem x4_d03 : dist (x4 0) (x4 3) = Real.sqrt 3 := by
  rw [x4_0, x4_3, dist_vec_eq_sqrt]
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- witness 键角余弦为零（即键角 `π/2`）。

The witness bond angle has cosine `0`, i.e. the angle is `π/2`. -/
theorem witness_cosAngle : cosAngle x4 (0, 1, 2) = 0 := by
  unfold cosAngle
  simp only [x4_0, x4_1, x4_2, sub_vec3]
  simp [inner_vec3, norm_vec3]

theorem witness_bondAngle : bondAngle x4 (0, 1, 2) = Real.pi / 2 := by
  rw [bondAngle, witness_cosAngle, Real.arccos_zero]

/-- witness 扭转余弦为零（法向正交，扭转角 `π/2`）。

The witness torsion has cosine `0`: the plane normals are orthogonal, so
the torsion angle is `π/2`. -/
theorem witness_cosTorsion : cosTorsion x4 (0, 1, 2, 3) = 0 := by
  unfold cosTorsion
  simp only [x4_0, x4_1, x4_2, x4_3, sub_vec3, cross_vec3]
  simp [inner_vec3, norm_vec3]

theorem witness_torsionAngle : torsionAngle x4 (0, 1, 2, 3) = Real.pi / 2 := by
  rw [torsionAngle, witness_cosTorsion, Real.arccos_zero]

/-- witness 扭转相位处于极小：`cos(nφ − γ) = cos(2·π/2 − 0) = −1`。

The witness torsion phase sits at its minimum:
`cos(nφ − γ) = cos(2·π/2 − 0) = −1`. -/
theorem witness_torsion_min :
    Real.cos ((ff4.period (0, 1, 2, 3) : ℝ) * torsionAngle x4 (0, 1, 2, 3)
      - ff4.phase (0, 1, 2, 3)) = -1 := by
  rw [witness_torsionAngle]
  have hcast : ((ff4.period (0, 1, 2, 3) : ℕ) : ℝ) = 2 := by simp [ff4]
  have hphase : ff4.phase (0, 1, 2, 3) = 0 := by simp [ff4]
  rw [hcast, hphase, show ((2:ℝ) * (Real.pi / 2) - (0:ℝ)) = Real.pi from by ring]
  exact Real.cos_pi

/-- witness 非键对 `(0, 3)` 处于 LJ 井底：距离 `√3` 满足
`r^6 = 27 = 2A/B`，对势取 `−1/27 = −B²/(4A)`。

The witness nonbonded pair `(0, 3)` sits at its Lennard-Jones well: the
distance `√3` satisfies `r^6 = 27 = 2A/B` and the pair energy is
`−1/27 = −B²/(4A)`. -/
theorem witness_pair : nonbondedPairEnergy ff4 x4 (0, 3)
    = -((ff4.ljB (0, 3)) ^ 2 / (4 * ff4.ljA (0, 3))) := by
  have h6 : (Real.sqrt 3) ^ 6 = 27 := by
    rw [show (6:ℕ) = 2 + 2 + 2 from rfl, pow_add, pow_add]
    simp only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    norm_num
  have h12 : (Real.sqrt 3) ^ 12 = 729 := by
    rw [show (12:ℕ) = 6 + 6 from rfl, pow_add, h6]
    norm_num
  simp only [nonbondedPairEnergy, ljPairEnergy, coulombPairEnergy, x4_d03]
  simp only [ff4]
  rw [h12, h6]
  norm_num

/-- 四原子 witness 同时取到全部四类项的极小，故为全局极小，且位阻能恰为
`−1/27`（键项 `0` + 角项 `0` + 扭转项 `0` + 非键井深 `−1/27`）。由主定理
二完成，非定义展开。

The four-atom witness simultaneously minimizes all four term classes, so
it is a global minimizer with steric energy exactly `−1/27` (bond `0` +
angle `0` + torsion `0` + nonbonded well `−1/27`), by the global-minimum
theorem — not a definitional unfolding. -/
theorem witness_globalMin :
    (∀ y : Pos (Fin 4), stericEnergy ff4 x4 ≤ stericEnergy ff4 y)
      ∧ stericEnergy ff4 x4 = -1 / 27 := by
  obtain ⟨h1, h2⟩ := isGlobalMin_stericEnergy ff4 x4
    (fun b hb => by
      simp only [ff4, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · rw [x4_d01]; rfl
      · rw [x4_d12]; rfl
      · rw [x4_d23]; rfl)
    (fun a ha => by
      rcases Finset.mem_singleton.mp ha with rfl
      exact witness_bondAngle)
    (fun t ht => by
      rcases Finset.mem_singleton.mp ht with rfl
      exact witness_torsion_min)
    (fun p hp => by
      rcases Finset.mem_singleton.mp hp with rfl
      exact witness_pair)
    (fun p hp => by
      rcases Finset.mem_singleton.mp hp with rfl
      simp only [ff4]
      norm_num)
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [ff4, Finset.sum_singleton]
  norm_num

end Examples

end MM
