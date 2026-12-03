/-
  Theory TH-000058 — Slater- and Gaussian-Type Basis Functions
  Proofs.Properties / 性质模块：分子轨道展开的线性结构、系数可恢复性、收缩函数的线性结构，
  以及 6-31G ⊂ 6-31G* ⊂ 6-31G** 的加极化偏序.

  【中文】本模块证明：
  * `expandMO` 关于展开系数是线性的（零系数、和、标量倍）；
  * 在基函数线性无关这一显式假设下，展开系数由分子轨道唯一确定（`expandMO_injective`）；
  * 收缩 Gaussian 型函数关于收缩系数是线性的，且单个原初的收缩函数就是一个 GTO；
  * `Polarizes` 是自反、传递的加极化关系，保持内层/价层收缩方案不变、极化函数个数不减，
    且 6-31G ⊂ 6-31G* ⊂ 6-31G** 严格成立（反向不成立）。

  [English] This module proves:
  * `expandMO` is linear in the expansion coefficients (zero coefficients, sums, scalar multiples);
  * under the explicit hypothesis that the basis functions are linearly independent, the expansion
    coefficients are uniquely determined by the molecular orbital (`expandMO_injective`);
  * a contracted Gaussian-type function is linear in the contraction coefficients, and a
    one-primitive contraction is a single GTO;
  * `Polarizes` is a reflexive and transitive polarization-augmentation relation that keeps the
    core/valence contraction schemes and does not decrease the number of polarization functions, and
    6-31G ⊂ 6-31G* ⊂ 6-31G** holds strictly (the converse fails).
-/
import Definitions

namespace BASIS

open scoped BigOperators

/-! ## The MO expansion is linear in the coefficients -/

/--
【中文】零系数向量给出零分子轨道。

[English] The zero coefficient vector gives the zero molecular orbital.
-/
theorem expandMO_zero {n : ℕ} (B : AtomCenteredBasis n) : expandMO B 0 = 0 := by
  funext r
  simp [expandMO]

/--
【中文】展开对系数可加：`expandMO B (c + c') = expandMO B c + expandMO B c'`。

[English] The expansion is additive in the coefficients: `expandMO B (c + c') = expandMO B c + expandMO B c'`.
-/
theorem expandMO_add {n : ℕ} (B : AtomCenteredBasis n) (c c' : Fin n → ℝ) :
    expandMO B (c + c') = fun r => expandMO B c r + expandMO B c' r := by
  funext r
  simp only [expandMO, Pi.add_apply, Finset.sum_add_distrib, add_mul]

/--
【中文】展开对系数齐次：把全部系数乘以 `a` 等于把分子轨道乘以 `a`。

[English] The expansion is homogeneous in the coefficients: multiplying all coefficients by `a`
multiplies the molecular orbital by `a`.
-/
theorem expandMO_const_mul {n : ℕ} (B : AtomCenteredBasis n) (a : ℝ) (c : Fin n → ℝ) :
    expandMO B (fun i => a * c i) = fun r => a * expandMO B c r := by
  funext r
  simp only [expandMO, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/--
【中文】系数相同的两个展开给出同一个分子轨道。

[English] Two expansions with equal coefficients give the same molecular orbital.
-/
theorem expandMO_congr {n : ℕ} (B : AtomCenteredBasis n) {c c' : Fin n → ℝ} (h : c = c') :
    expandMO B c = expandMO B c' := by
  rw [h]

/--
【中文】若有限基组的基函数线性无关，则分子轨道展开的系数由分子轨道唯一确定：展开映射
`expandMO B` 是单射。线性无关性作为显式假设 `h` 出现，不隐藏在定义中。

[English] If the functions of the finite basis set are linearly independent, then the expansion
coefficients are uniquely determined by the molecular orbital: the expansion map `expandMO B` is
injective. Linear independence appears as the explicit hypothesis `h` and is not hidden in any
definition.
-/
theorem expandMO_injective {n : ℕ} (B : AtomCenteredBasis n)
    (h : LinearIndependent ℝ (fun i => (B.funcs i).eval)) :
    Function.Injective (expandMO B) := by
  intro c c' hEq
  have hzero : ∑ i, (c i - c' i) • (B.funcs i).eval = 0 := by
    funext r
    simp only [Pi.zero_apply]
    have h1 : (∑ i, (c i - c' i) • (B.funcs i).eval) r =
        ∑ i, (c i - c' i) * (B.funcs i).eval r := by
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : (∑ i, (c i - c' i) * (B.funcs i).eval r) =
        (∑ i, c i * (B.funcs i).eval r) - (∑ i, c' i * (B.funcs i).eval r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have h2 : expandMO B c r = expandMO B c' r := congrFun hEq r
    simp only [expandMO] at h2
    rw [h1, h3, h2, sub_self]
  funext i
  have h4 : c i - c' i = 0 := (Fintype.linearIndependent_iff.mp h) (fun j => c j - c' j) hzero i
  linarith

/-! ## Contracted Gaussian-type functions -/

/--
【中文】只含一个原初的收缩函数就是一个 Gaussian 型轨道。

[English] A contraction with a single primitive is one Gaussian-type orbital.
-/
theorem contractedGTO_one (coef expo : Fin 1 → ℝ) (A : Vec3) (l m n : ℕ) (r : Vec3) :
    contractedGTO 1 coef expo A l m n r = gtoCentered A (coef 0) (expo 0) l m n r := by
  simp [contractedGTO]

/--
【中文】收缩系数全为零的收缩函数恒为零。

[English] A contracted function whose contraction coefficients are all zero is identically zero.
-/
theorem contractedGTO_zero_coef (k : ℕ) (expo : Fin k → ℝ) (A : Vec3) (l m n : ℕ) (r : Vec3) :
    contractedGTO k (fun _ => 0) expo A l m n r = 0 := by
  unfold contractedGTO
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [gtoCentered, gto]

/--
【中文】收缩函数关于收缩系数可加。

[English] A contracted function is additive in the contraction coefficients.
-/
theorem contractedGTO_add_coef (k : ℕ) (coef coef' expo : Fin k → ℝ) (A : Vec3) (l m n : ℕ)
    (r : Vec3) :
    contractedGTO k (fun i => coef i + coef' i) expo A l m n r =
      contractedGTO k coef expo A l m n r + contractedGTO k coef' expo A l m n r := by
  simp only [contractedGTO, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gtoCentered, gto]
  ring

/-! ## The polarization-augmentation order -/

/--
【中文】`Polarizes` 是自反的。

[English] `Polarizes` is reflexive.
-/
theorem polarizes_refl (s : BasisSetSpec) : Polarizes s s :=
  ⟨rfl, rfl, [], by simp⟩

/--
【中文】`Polarizes` 是传递的。

[English] `Polarizes` is transitive.
-/
theorem polarizes_trans {s t u : BasisSetSpec} (h1 : Polarizes s t) (h2 : Polarizes t u) :
    Polarizes s u := by
  rcases h1 with ⟨hc1, hv1, e1, hp1⟩
  rcases h2 with ⟨hc2, hv2, e2, hp2⟩
  refine ⟨hc2.trans hc1, hv2.trans hv1, e1 ++ e2, ?_⟩
  rw [hp2, hp1, List.append_assoc]

/--
【中文】加极化不会减少极化函数的个数。

[English] Polarization augmentation does not decrease the number of polarization functions.
-/
theorem polarizes_nPolarization_le {s t : BasisSetSpec} (h : Polarizes s t) :
    s.nPolarization ≤ t.nPolarization := by
  rcases h with ⟨_, _, extra, hp⟩
  simp only [BasisSetSpec.nPolarization, hp, List.length_append]
  exact Nat.le_add_right _ _

/--
【中文】加极化保持内层与价层的收缩方案（从而原初 GTO 总数）不变。

[English] Polarization augmentation keeps the core and valence contraction schemes (and hence the total
number of primitive GTOs) unchanged.
-/
theorem polarizes_totalPrimitives_eq {s t : BasisSetSpec} (h : Polarizes s t) :
    t.totalPrimitives = s.totalPrimitives := by
  rcases h with ⟨hc, hv, _⟩
  simp only [BasisSetSpec.totalPrimitives, ContractedShell.totalPrimitives, hc, hv]

/--
【中文】6-31G 加极化得到 6-31G*。

[English] Polarization augmentation of 6-31G gives 6-31G*.
-/
theorem g631_polarizes_g631Star : Polarizes g631 g631Star :=
  ⟨rfl, rfl, [dOnHeavy], rfl⟩

/--
【中文】6-31G* 再加极化得到 6-31G**。

[English] Further polarization augmentation of 6-31G* gives 6-31G**.
-/
theorem g631Star_polarizes_g631StarStar : Polarizes g631Star g631StarStar :=
  ⟨rfl, rfl, [pOnHydrogen], rfl⟩

/--
【中文】6-31G** 保持 6-31G 的内层与价层收缩方案（6 + 3 + 1 个原初 GTO）。

[English] 6-31G** keeps the core and valence contraction schemes of 6-31G (6 + 3 + 1 primitive GTOs).
-/
theorem g631StarStar_keeps_g631_contractions :
    g631StarStar.totalPrimitives = g631.totalPrimitives :=
  polarizes_totalPrimitives_eq (polarizes_trans g631_polarizes_g631Star g631Star_polarizes_g631StarStar)

/--
【中文】加极化关系严格：6-31G* 不是 6-31G 的加极化结果（反向不成立）。

[English] The polarization relation is strict: 6-31G* is not a polarization augmentation of 6-31G (the
converse fails).
-/
theorem not_g631Star_polarizes_g631 : ¬ Polarizes g631Star g631 := by
  rintro ⟨_, _, extra, hp⟩
  have h : ([] : List PolarizationFunction) = dOnHeavy :: extra := hp
  simp at h

/--
【中文】加极化关系严格：6-31G** 不是 6-31G* 的加极化结果。

[English] The polarization relation is strict: 6-31G** is not a polarization augmentation of 6-31G*.
-/
theorem not_g631StarStar_polarizes_g631Star : ¬ Polarizes g631StarStar g631Star := by
  rintro ⟨_, _, extra, hp⟩
  have h : ([dOnHeavy] : List PolarizationFunction) = dOnHeavy :: pOnHydrogen :: extra := hp
  simp at h

/-! ## Polarization functions on heavy atoms and on hydrogen -/

/--
【中文】6-31G* 的极化函数全部加在重原子上（卡片：重原子加 d 函数）。

[English] All polarization functions of 6-31G* are added on heavy atoms (the card: d functions on heavy
atoms).
-/
theorem g631Star_no_hydrogen_polarization :
    ∀ f ∈ g631Star.polarization, f.onHydrogen = false := by
  intro f hf
  have hf' : f ∈ ([dOnHeavy] : List PolarizationFunction) := hf
  simp only [List.mem_singleton] at hf'
  rw [hf']
  rfl

/--
【中文】6-31G** 含有加在氢原子上的极化函数（卡片：H 再加 p 函数）。

[English] 6-31G** contains a polarization function on hydrogen (the card: also p functions on H).
-/
theorem g631StarStar_has_hydrogen_polarization :
    ∃ f ∈ g631StarStar.polarization, f.onHydrogen = true := by
  refine ⟨pOnHydrogen, ?_, rfl⟩
  have h : pOnHydrogen ∈ ([dOnHeavy, pOnHydrogen] : List PolarizationFunction) := by simp
  exact h

/-! ## Primitive and function counts of the named contraction schemes -/

/--
【中文】STO-3G 的收缩方案：每个 STO 由 3 个原初 GTO 收缩而成，对应 1 个收缩函数。

[English] The STO-3G contraction scheme: each STO is contracted from 3 primitive GTOs, giving 1
contracted function.
-/
theorem sto3GShell_counts : sto3GShell.totalPrimitives = 3 ∧ sto3GShell.nFunctions = 1 := by
  decide

/--
【中文】6-31G 内层：一个由 6 个 GTO 收缩而成的函数。

[English] The 6-31G core: one function contracted from 6 GTOs.
-/
theorem g631_core_counts : g631.core.totalPrimitives = 6 ∧ g631.core.nFunctions = 1 := by
  decide

/--
【中文】6-31G 价层：3 个与 1 个 GTO 收缩而成的两个函数。

[English] The 6-31G valence: two functions contracted from 3 and 1 GTOs.
-/
theorem g631_valence_counts : g631.valence.totalPrimitives = 4 ∧ g631.valence.nFunctions = 2 := by
  decide

/--
【中文】6-31G 每个原子的内层与价层共使用 6 + 3 + 1 = 10 个原初 GTO、3 个收缩函数。

[English] Per atom, 6-31G uses 6 + 3 + 1 = 10 primitive GTOs and 3 contracted functions in its core and
valence shells.
-/
theorem g631_counts : g631.totalPrimitives = 10 ∧ g631.nFunctions = 3 := by
  decide

/--
【中文】极化函数个数沿 6-31G ⊂ 6-31G* ⊂ 6-31G** 严格增加。

[English] The number of polarization functions increases strictly along 6-31G ⊂ 6-31G* ⊂ 6-31G**.
-/
theorem polarization_counts_strict :
    g631.nPolarization = 0 ∧ g631Star.nPolarization = 1 ∧ g631StarStar.nPolarization = 2 := by
  decide

/--
【中文】6-31G* 不含氢原子上的极化函数，6-31G** 恰含一个。

[English] 6-31G* has no polarization function on hydrogen, while 6-31G** has exactly one.
-/
theorem hydrogen_polarization_counts :
    g631Star.nHydrogenPolarization = 0 ∧ g631StarStar.nHydrogenPolarization = 1 := by
  decide

/--
【中文】极化函数的角动量：重原子上的 d 函数 `l = 2`，氢原子上的 p 函数 `l = 1`，且 `1 < 2`。

[English] Angular momenta of the polarization functions: the d function on heavy atoms has `l = 2`, the
p function on hydrogen has `l = 1`, and `1 < 2`.
-/
theorem polarization_angular_momenta :
    dOnHeavy.l = 2 ∧ pOnHydrogen.l = 1 ∧ pOnHydrogen.l < dOnHeavy.l := by
  decide

end BASIS
