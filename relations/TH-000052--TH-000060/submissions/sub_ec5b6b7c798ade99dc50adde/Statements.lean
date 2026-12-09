/-
  Relation TH-000052 (Slater determinant) ⟷ TH-000060 (eightfold symmetry of
  two-electron integrals) — statements and proofs /
  关系 TH-000052（Slater 行列式）⟷ TH-000060（双电子积分八重对称性）——声明与证明。

  【中文】两条理论都在"电子标签置换"这一共同对象上作断言，但取到的特征标不同：
  Slater 振幅在标签交换下取符号特征标 `-1`，双电子库仑积分取平凡特征标 `+1`。
  本文件把这一对照写成一条可机械检查的组合声明，并给出非平凡性见证。
  [English] Both theories assert something about the permutation of electron labels,
  but under opposite characters: the Slater amplitude picks up the sign `-1`, the
  two-electron Coulomb integral picks up `+1`. The file states this contrast as one
  checkable composition and supplies non-vacuity witnesses.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ChemRelation

open MeasureTheory

/-! ## 桥接：实轨道提升 / Bridge: lifting real orbitals -/

/-- 把实轨道提升为复轨道，使右侧的实轨道可以喂给左侧的复振幅。/
    Lift a real orbital to a complex one so the right-hand real orbitals can feed
    the left-hand complex amplitude. -/
def lift {ι X : Type*} (χ : ι → X → ℝ) : ι → X → ℂ := fun i x => (χ i x : ℂ)

/-! ## 左侧：电子标签置换的符号特征标 / Left: the sign character -/

/-- Slater 振幅在电子标签置换下按置换符号变换。/
    The Slater amplitude transforms by the permutation sign under relabelling. -/
theorem wave_permute {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) (x : Fin N → X)
    (σ : Equiv.Perm (Fin N)) :
    SD.wave χ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * SD.wave χ x := by
  have hmat : SD.orbitalMatrix χ (x ∘ σ) = (SD.orbitalMatrix χ x).submatrix σ id := rfl
  unfold SD.wave
  rw [hmat, Matrix.det_permute]
  ring

/-- 交换两个不同电子标签使振幅变号。/
    Swapping two distinct electron labels flips the sign of the amplitude. -/
theorem wave_exchange {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) (x : Fin N → X)
    (i j : Fin N) (h : i ≠ j) :
    SD.wave χ (x ∘ Equiv.swap i j) = - SD.wave χ x := by
  rw [wave_permute, Equiv.Perm.sign_swap h]
  simp

/-! ## 右侧：电子标签交换的平凡特征标 / Right: the trivial character -/

/-- 双电子库仑积分对两电子变量的交换不敏感（Fubini + 距离对称）。/
    The two-electron Coulomb integral is insensitive to exchanging the two electron
    variables (Fubini plus symmetry of the distance). -/
theorem eri_exchange {ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (χ : ι → X → ℝ) (a b : ι × ι)
    (h : Integrable (Function.uncurry (ERISYM.integrand χ (a, b))) (μ.prod μ)) :
    ERISYM.eri μ χ (a, b) = ERISYM.eri μ χ (b, a) := by
  unfold ERISYM.eri
  rw [integral_integral_swap h]
  apply congrArg (fun f : X → ℝ => ∫ x, f x ∂μ)
  funext x
  apply congrArg (fun f : X → ℝ => ∫ y, f y ∂μ)
  funext y
  simp only [ERISYM.integrand]
  rw [dist_comm y x]
  ac_rfl

/-! ## 主关系声明 / Main relation statement -/

/-- **主声明**：同一电子标签交换，对振幅取符号特征标、对库仑积分取平凡特征标，
    而对概率密度 `|Ψ|²` 又是平凡的——反对称性对库仑观测量不可见。/
    **Main statement**: the same electron-label swap acts with the sign character on
    the amplitude, trivially on the Coulomb integral, and trivially on the density
    `|Ψ|²` — antisymmetry is invisible to the Coulomb observable. -/
theorem Result {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (χ : Fin 2 → X → ℝ) (x : Fin 2 → X)
    (h : Integrable (Function.uncurry (ERISYM.integrand χ
      ((((0 : Fin 2), 1)), (((1 : Fin 2), 0))))) (μ.prod μ)) :
    (SD.wave (lift χ) (x ∘ Equiv.swap 0 1) = - SD.wave (lift χ) x) ∧
    (ERISYM.eri μ χ ((((0 : Fin 2), 1)), (((1 : Fin 2), 0)))
      = ERISYM.eri μ χ ((((1 : Fin 2), 0)), (((0 : Fin 2), 1)))) ∧
    (Complex.normSq (SD.wave (lift χ) (x ∘ Equiv.swap 0 1))
      = Complex.normSq (SD.wave (lift χ) x)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact wave_exchange (lift χ) x 0 1 (by decide)
  · exact eri_exchange μ χ _ _ h
  · rw [wave_exchange (lift χ) x 0 1 (by decide)]
    exact Complex.normSq_neg _

/-! ## 非平凡性：符号特征标不是零号 / Non-vacuity: the sign is real -/

/-- 只要振幅非零，标签交换就不是不变操作：符号特征标真实存在。/
    Whenever the amplitude is nonzero, the label swap is not an invariance: the sign
    character is genuine. -/
theorem amplitude_not_invariant {X : Type*} (χ : Fin 2 → X → ℝ) (x : Fin 2 → X)
    (hw : SD.wave (lift χ) x ≠ 0) :
    SD.wave (lift χ) (x ∘ Equiv.swap 0 1) ≠ SD.wave (lift χ) x := by
  intro h
  rw [wave_exchange (lift χ) x 0 1 (by decide)] at h
  have hsum : SD.wave (lift χ) x + SD.wave (lift χ) x = 0 := by
    nth_rewrite 1 [← h]
    ring
  have h2 : (2 : ℂ) * SD.wave (lift χ) x = 0 := by rw [two_mul]; exact hsum
  exact hw ((mul_eq_zero.mp h2).resolve_left (by norm_num))

/-- 具体玩具轨道：`χ₀ ≡ 1`，`χ₁ = 1_{x=0}`。/
    Toy orbitals: `χ₀ ≡ 1` and `χ₁ = 1_{x=0}`. -/
def toyOrbital : Fin 2 → Fin 2 → ℝ := fun i x => if i = 0 then 1 else if x = 0 then 1 else 0

/-- 见证：该玩具振幅非零，因此符号特征标不是空真。/
    Witness: the toy amplitude is nonzero, so the sign character is not vacuous. -/
theorem nonzero_witness : SD.wave (lift toyOrbital) (fun x : Fin 2 => x) ≠ 0 := by
  rw [SD.wave, Matrix.det_fin_two]
  simp [SD.orbitalMatrix, lift, toyOrbital]

/-- 零轨道在 Lebesgue 测度下的库仑被积函数可积（恒为零）。/
    The Coulomb integrand of the zero orbital is integrable for Lebesgue measure
    (it vanishes identically). -/
theorem zeroIntegrable :
    Integrable (Function.uncurry (ERISYM.integrand (fun _ (_ : ℝ) => (0 : ℝ))
      ((((0 : Fin 2), 1)), (((1 : Fin 2), 0))))) ((volume : Measure ℝ).prod volume) := by
  have hz : Function.uncurry (ERISYM.integrand (fun _ (_ : ℝ) => (0 : ℝ))
      ((((0 : Fin 2), 1)), (((1 : Fin 2), 0)))) = (0 : ℝ × ℝ → ℝ) := by
    funext p
    show ERISYM.integrand (fun _ (_ : ℝ) => (0 : ℝ))
      ((((0 : Fin 2), 1)), (((1 : Fin 2), 0))) p.1 p.2 = 0
    simp [ERISYM.integrand]
  rw [hz]
  exact integrable_zero (ℝ × ℝ) ℝ ((volume : Measure ℝ).prod volume)

/-- 具体见证：在零轨道与 Lebesgue 测度下主声明成立（由主声明直接实例化）。/
    Concrete witness: the main statement holds for the zero orbital and Lebesgue
    measure, obtained by instantiating the main statement. -/
theorem exampleBridge :
    (SD.wave (lift (fun _ (_ : ℝ) => (0 : ℝ))) ((fun _ : Fin 2 => 0) ∘ Equiv.swap 0 1)
        = - SD.wave (lift (fun _ (_ : ℝ) => (0 : ℝ))) (fun _ : Fin 2 => 0)) ∧
    (ERISYM.eri (volume : Measure ℝ) (fun _ (_ : ℝ) => (0 : ℝ))
        ((((0 : Fin 2), 1)), (((1 : Fin 2), 0)))
      = ERISYM.eri (volume : Measure ℝ) (fun _ (_ : ℝ) => (0 : ℝ))
        ((((1 : Fin 2), 0)), (((0 : Fin 2), 1)))) ∧
    (Complex.normSq (SD.wave (lift (fun _ (_ : ℝ) => (0 : ℝ)))
        ((fun _ : Fin 2 => 0) ∘ Equiv.swap 0 1))
      = Complex.normSq (SD.wave (lift (fun _ (_ : ℝ) => (0 : ℝ))) (fun _ : Fin 2 => 0))) :=
  Result (volume : Measure ℝ) (fun _ (_ : ℝ) => (0 : ℝ)) (fun _ => 0) zeroIntegrable

end ChemRelation
