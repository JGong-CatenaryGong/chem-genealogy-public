/-
  Relation package: TH-000039 × TH-000087

  Statements.lean — 主声明、相容性边界/排除点引理与具体见证。
  Statements.lean — main declaration, compatibility-boundary/exclusion lemmas, and
  concrete witnesses.

  【中文】主声明 `ChemRelation.Result` 在显式桥前提 B1（`Bridge.lambda_eq`：两侧的
  重组能是同一个量）下断言：

  1. Stokes 位移等于 $2\lambda$（左侧主结果）；
  2. 也等于两倍右侧重组能；
  3. 等于 $2\hbar\omega S$；
  4. 等于 $2\hbar\omega$ 乘右侧 Franck–Condon Poisson 谱的均值
     $\sum_v vP_v$（条件组合的主跨侧恒等式）；
  5. 等于 $2\hbar\omega$ 乘该谱的方差（Fano 因子一）；
  6. 与 $e_{00}$ 无关。

  配套声明给出：有位移时的正性（`Result_positivity`）、无位移时的极限退化
  （`Result_collapse`）、桥前提 λ 的必要性/排除点（`Result_exclusion`），以及
  具体数值见证（$m=\omega=\Delta q=1$、$h=1$，故 $\lambda_R=1/2$、$S=\pi$、
  $\hbar\omega=1/(2\pi)$、Stokes 位移 $=1=2\hbar\omega\pi$）与 λ 错配时的
  $2\neq1$ 反例。

  [English] Under the explicit bridge premise B1 (`Bridge.lambda_eq`: both sides'
  reorganization energies are the same quantity) the main declaration
  `ChemRelation.Result` asserts:

  1. the Stokes shift equals $2\lambda$ (the left main result);
  2. it also equals twice the right reorganization energy;
  3. it equals $2\hbar\omega S$;
  4. it equals $2\hbar\omega$ times the mean $\sum_v vP_v$ of the right
     Franck–Condon Poisson spectrum (the main cross identity of the conditional
     composition);
  5. it equals $2\hbar\omega$ times that spectrum's variance (Fano factor one);
  6. it is independent of $e_{00}$.

  Companion declarations give positivity for a displaced equilibrium
  (`Result_positivity`), the no-displacement regime limit (`Result_collapse`), the
  necessity of the λ bridge / exclusion point (`Result_exclusion`), and concrete
  numerical witnesses ($m=\omega=\Delta q=1$, $h=1$, hence $\lambda_R=1/2$, $S=\pi$,
  $\hbar\omega=1/(2\pi)$, Stokes shift $=1=2\hbar\omega\pi$) as well as the
  $2\neq1$ counterexample for a mismatched λ.
-/
import Proofs

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-! ### Main declaration / 主声明 -/

/-- **主声明（条件组合 / conditional composition）**：设桥接对象 `B` 把左侧
    TH-000039 的重组参数 $\lambda$ 与右侧 TH-000087 等频纯位移谐振模型的
    `reorganizationEnergy` 识别为同一个重组能（桥前提 B1，结构字段
    `B.lambda_eq`）。则对任意 0–0 能量 $e_{00}$：

    1. $\Delta E_{\mathrm{Stokes}}=2\lambda$；
    2. $\Delta E_{\mathrm{Stokes}}=2\lambda_R$；
    3. $\Delta E_{\mathrm{Stokes}}=2\hbar\omega S$；
    4. $\Delta E_{\mathrm{Stokes}}=2\hbar\omega\sum_v vP_v$（主跨侧恒等式）；
    5. $\Delta E_{\mathrm{Stokes}}=2\hbar\omega\sum_v(v-S)^2P_v$；
    6. 对任意 $e_{00}'$，$\Delta E_{\mathrm{Stokes}}(e_{00}')=\Delta E_{\mathrm{Stokes}}(e_{00})$。

    **Main declaration (conditional composition).** Let the bridge object `B` identify
    the left TH-000039 reorganization parameter $\lambda$ with the right TH-000087
    displaced equal-frequency model's `reorganizationEnergy` (bridge premise B1,
    structure field `B.lambda_eq`).  Then for every zero–zero energy $e_{00}$:
    (1) $\Delta E_{\mathrm{Stokes}}=2\lambda$; (2) $=2\lambda_R$;
    (3) $=2\hbar\omega S$; (4) $=2\hbar\omega\sum_v vP_v$ (the main cross identity);
    (5) $=2\hbar\omega\sum_v(v-S)^2P_v$; (6) the shift is independent of $e_{00}$. -/
theorem Result (B : Bridge) (e00 : ℝ) :
    (StokesShift.stokesShift B.lam e00 = 2 * B.lam) ∧
      (StokesShift.stokesShift B.lam e00 = 2 * B.model.reorganizationEnergy) ∧
      (StokesShift.stokesShift B.lam e00 = 2 * B.hbarOmega * B.model.S) ∧
      (StokesShift.stokesShift B.lam e00 = 2 * B.hbarOmega * B.mean) ∧
      (StokesShift.stokesShift B.lam e00 = 2 * B.hbarOmega * B.variance) ∧
      (∀ e00' : ℝ,
        StokesShift.stokesShift B.lam e00' = StokesShift.stokesShift B.lam e00) :=
  ⟨StokesShift.stokes_shift_eq_two_lambda B.lam e00,
    B.shift_eq_two_reorganization e00,
    B.shift_eq_two_hbarOmega_S e00,
    B.shift_eq_two_hbarOmega_mean e00,
    B.shift_eq_two_hbarOmega_variance e00,
    fun e00' => B.shift_independent_of_e00 e00' e00⟩

/-- **正性**：有位移（$\Delta q\neq0$）时，左侧 $\lambda$、右侧谱的均值与方差、
    以及 Stokes 位移全为正；右侧 `S_nonneg` 与 `S_eq_zero_iff` 提供的正性使左侧
    主定理假设 $0<\lambda$ 自动满足。
    **Positivity**: for a displaced equilibrium ($\Delta q\neq0$) the left $\lambda$,
    the right spectrum's mean and variance, and the Stokes shift are all positive; the
    positivity coming from the right `S_nonneg` and `S_eq_zero_iff` makes the left main
    theorem's hypothesis $0<\lambda$ automatic. -/
theorem Result_positivity (B : Bridge) (hΔ : B.model.Δq ≠ 0) (e00 : ℝ) :
    0 < B.lam ∧ 0 < B.mean ∧ 0 < B.variance ∧
      0 < StokesShift.stokesShift B.lam e00 :=
  ⟨B.lam_pos_of_displaced hΔ, B.mean_pos_of_displaced hΔ,
    B.variance_pos_of_displaced hΔ, B.shift_pos_of_displaced hΔ e00⟩

/-- **极限退化**：无位移（$\Delta q=0$，故 $S=0$、$\lambda_R=0$，桥前提迫使
    $\lambda=0$）时，$\lambda$、均值、方差与 Stokes 位移全为零，跨侧恒等式退化为
    $0=2\hbar\omega\cdot0$。
    **Regime limit**: with no displacement ($\Delta q=0$, hence $S=0$,
    $\lambda_R=0$, and the bridge forces $\lambda=0$) the left $\lambda$, the mean, the
    variance and the Stokes shift all vanish; the cross identity degenerates to
    $0=2\hbar\omega\cdot0$. -/
theorem Result_collapse (B : Bridge) (hΔ : B.model.Δq = 0) (e00 : ℝ) :
    B.lam = 0 ∧ B.mean = 0 ∧ B.variance = 0 ∧
      StokesShift.stokesShift B.lam e00 = 0 :=
  B.collapse_of_no_displacement hΔ e00

/-- **排除点（桥前提必要性）**：固定右侧模型，若左侧取 $\lambda'\neq\lambda_R$，则
    跨侧恒等式 $\Delta E_{\mathrm{Stokes}}(\lambda')=2\hbar\omega\bar v$ 失效。
    **Exclusion point (necessity of the bridge premise)**: with the right model fixed,
    if the left side takes $\lambda'\neq\lambda_R$ then the cross identity
    $\Delta E_{\mathrm{Stokes}}(\lambda')=2\hbar\omega\bar v$ fails. -/
theorem Result_exclusion (B : Bridge) (lam' : ℝ) (h : lam' ≠ B.lam) (e00 : ℝ) :
    StokesShift.stokesShift lam' e00 ≠ 2 * B.hbarOmega * B.mean :=
  B.shift_ne_of_lambda_ne lam' h e00

/-! ### Concrete numerical witnesses / 具体数值见证 -/

/-- 具体物理常数（全部取 1；$h=1$ 使 $\hbar=1/(2\pi)$）。
    Concrete physical constants (all set to one; $h=1$ gives $\hbar=1/(2\pi)$). -/
def witnessConstants : ChemLean.Kernel.PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- 具体振动模型：$m=1$、$\omega=1$、$\Delta q=1$、$h=1$，故
    $\hbar=1/(2\pi)$、$\lambda_R=1/2$、$S=\pi$。
    Concrete vibronic model: $m=1$, $\omega=1$, $\Delta q=1$, $h=1$, hence
    $\hbar=1/(2\pi)$, $\lambda_R=1/2$, $S=\pi$. -/
def witnessModel : FCPOIS.DisplacedEqualFrequencyModel where
  consts := witnessConstants
  m := 1
  ω := 1
  Δq := 1
  mass_pos := by norm_num
  omega_pos := by norm_num

/-- 具体桥接对象：$\lambda=\lambda_R=1/2$，桥前提 B1 按 `rfl` 成立。
    Concrete bridge object: $\lambda=\lambda_R=1/2$, with bridge premise B1 holding by
    `rfl`. -/
def witnessBridge : Bridge where
  lam := witnessModel.reorganizationEnergy
  model := witnessModel
  lambda_eq := rfl

/-- 见证的 $\lambda=1/2$。/ The witness $\lambda=1/2$. -/
theorem witness_lam : witnessBridge.lam = 1 / 2 := by
  unfold witnessBridge witnessModel FCPOIS.DisplacedEqualFrequencyModel.reorganizationEnergy
  norm_num

/-- 见证的 Huang–Rhys 因子 $S=\pi$。/ The witness Huang–Rhys factor $S=\pi$. -/
theorem witness_S_eq_pi : witnessModel.S = Real.pi := by
  unfold FCPOIS.DisplacedEqualFrequencyModel.S FCPOIS.DisplacedEqualFrequencyModel.hbar
    FCPOIS.reducedPlanck witnessModel witnessConstants
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- 见证的振动量子能量 $\hbar\omega=1/(2\pi)$。
    The witness vibrational quantum energy $\hbar\omega=1/(2\pi)$. -/
theorem witness_hbarOmega : witnessBridge.hbarOmega = 1 / (2 * Real.pi) := by
  unfold Bridge.hbarOmega witnessBridge witnessModel FCPOIS.DisplacedEqualFrequencyModel.hbar
    FCPOIS.reducedPlanck witnessConstants
  norm_num

/-- 见证的谱均值 $\bar v=S=\pi$。/ The witness spectrum mean $\bar v=S=\pi$. -/
theorem witness_mean_eq_pi : witnessBridge.mean = Real.pi := by
  rw [Bridge.mean_eq_S]
  show witnessModel.S = Real.pi
  exact witness_S_eq_pi

/-- 见证的 Stokes 位移 $=1$。/ The witness Stokes shift $=1$. -/
theorem witness_shift : StokesShift.stokesShift witnessBridge.lam 0 = 1 := by
  rw [StokesShift.stokes_shift_eq_two_lambda, witness_lam]
  norm_num

/-- 见证的跨侧恒等式右端 $2\hbar\omega\bar v=1$。
    The right-hand side of the witness cross identity, $2\hbar\omega\bar v=1$. -/
theorem witness_rhs : 2 * witnessBridge.hbarOmega * witnessBridge.mean = 1 := by
  rw [witness_hbarOmega, witness_mean_eq_pi]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **非空具体见证**：$\lambda=1/2>0$、$\bar v=\pi>0$、Stokes 位移 $=1>0$，且
    $1=2\hbar\omega\bar v$。既非空前提也非零值。
    **Nonempty concrete witness**: $\lambda=1/2>0$, $\bar v=\pi>0$, Stokes shift
    $=1>0$, and $1=2\hbar\omega\bar v$ — neither a vacuous premise nor a zero value. -/
theorem witness_value :
    witnessBridge.lam = 1 / 2 ∧ witnessBridge.mean = Real.pi ∧
      0 < witnessBridge.lam ∧ 0 < witnessBridge.mean ∧
      StokesShift.stokesShift witnessBridge.lam 0 = 1 ∧
      StokesShift.stokesShift witnessBridge.lam 0
        = 2 * witnessBridge.hbarOmega * witnessBridge.mean := by
  refine ⟨witness_lam, witness_mean_eq_pi, ?_, ?_, witness_shift, ?_⟩
  · rw [witness_lam]; norm_num
  · rw [witness_mean_eq_pi]; exact Real.pi_pos
  · exact Bridge.shift_eq_two_hbarOmega_mean witnessBridge 0

/-- **λ 错配的排除点见证**：取 $\lambda'=1\neq1/2=\lambda_R$，Stokes 位移为 $2$，
    而跨侧恒等式右端仍为 $1$；$2\neq1$，故 B1 必须显式保留。
    **Exclusion witness for a mismatched λ**: with $\lambda'=1\neq1/2=\lambda_R$ the
    Stokes shift is $2$ while the cross identity's right-hand side is still $1$;
    $2\neq1$, so B1 must be kept explicit. -/
theorem exclusion_witness :
    StokesShift.stokesShift 1 0 = 2 ∧
      2 * witnessBridge.hbarOmega * witnessBridge.mean = 1 ∧
      StokesShift.stokesShift 1 0 ≠ 2 * witnessBridge.hbarOmega * witnessBridge.mean := by
  have hshift : StokesShift.stokesShift 1 0 = 2 := by
    rw [StokesShift.stokes_shift_eq_two_lambda]
    norm_num
  refine ⟨hshift, witness_rhs, ?_⟩
  rw [hshift, witness_rhs]
  norm_num

/-- 具体零位移模型：$m=1$、$\omega=1$、$\Delta q=0$、$h=1$。
    Concrete zero-displacement model: $m=1$, $\omega=1$, $\Delta q=0$, $h=1$. -/
def witnessModelZero : FCPOIS.DisplacedEqualFrequencyModel where
  consts := witnessConstants
  m := 1
  ω := 1
  Δq := 0
  mass_pos := by norm_num
  omega_pos := by norm_num

/-- 具体零位移桥接对象：$\lambda=0=\lambda_R$。/ Concrete zero-displacement bridge
    object: $\lambda=0=\lambda_R$. -/
def witnessBridgeZero : Bridge where
  lam := 0
  model := witnessModelZero
  lambda_eq := by
    unfold witnessModelZero FCPOIS.DisplacedEqualFrequencyModel.reorganizationEnergy
    norm_num

/-- **极限退化的具体见证**：零位移时 $\lambda=0$、$\bar v=0$、方差 $=0$、
    Stokes 位移 $=0$。 / **Concrete witness of the regime limit**: with zero
    displacement $\lambda=0$, $\bar v=0$, variance $=0$ and Stokes shift $=0$. -/
theorem witness_collapse (e00 : ℝ) :
    witnessBridgeZero.lam = 0 ∧ witnessBridgeZero.mean = 0 ∧
      witnessBridgeZero.variance = 0 ∧
      StokesShift.stokesShift witnessBridgeZero.lam e00 = 0 :=
  Result_collapse witnessBridgeZero rfl e00

end

end ChemRelation
