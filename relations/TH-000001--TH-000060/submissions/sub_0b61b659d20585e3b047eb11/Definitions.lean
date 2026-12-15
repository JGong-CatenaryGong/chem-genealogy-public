/-
  Bridge vocabulary for the relation study

    left  TH-000001 v3  Born–Oppenheimer approximation (single-surface domain)
    right TH-000060 v3  Eightfold symmetry of two-electron integrals

  Everything below is *new* material of this relation package (the two
  interfaces live in `Proofs/LeftInterface.lean` and `Proofs/RightInterface.lean`
  and are copies of the accepted submissions).

  桥前提与符号映射。左侧接口见 `Proofs/LeftInterface.lean`，右侧接口见
  `Proofs/RightInterface.lean`；本文件只放关系研究自己的词汇。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open MeasureTheory

/-! ## BP-1 — carrier convention (discharged by construction) -/

/-- **BP-1 (convention).** A left state label is read as an ordered pair of orbital indices,
so that an ordered pair of left states is *literally* a right quartet: the two carriers
`(ι × ι) × (ι × ι)` and `ERISYM.Quartet ι` are the same type, not merely in bijection.

把左侧的态标签读成一有序轨道指标对，于是“一对左侧态”与右侧的四元组是同一个类型
（不是仅仅同构），这条约定由构造直接消去。 -/
theorem bp1_carrier (ι : Type*) : ((ι × ι) × (ι × ι)) = ERISYM.Quartet ι := rfl

/-- **BP-2 (identification bridge under test).** At the clamped geometry `R` the adiabatic gap
of the left theory is asserted to equal the two-electron integral carried by the same pair of
state labels. This is the bridge that the relation result tests and excludes.

被检验的“等同桥”：在固定核构型 `R` 处，左侧绝热能隙等于同一对态标签所载的双电子积分。
这是本关系研究检验并排除的桥。 -/
def GapEqualsERI {Geom ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ι × ι)) (μ : Measure X) (χ : ι → X → ℝ) (R : Geom) : Prop :=
  ∀ a b : ι × ι, (BO.gap M R a b).val = ERISYM.eri μ χ (a, b)

/-- **BP-3 (explicit hypothesis).** The adiabatic surface is ERI-built: at every geometry the
surface energy of a state label is a function of the two-electron integral value carried by that
label. This is the standard quantum-chemical situation (molecular energies are functionals of the
one- and two-electron integrals over the orbital set) restricted to the minimal form needed here.

显式假设：绝热曲面由双电子积分构成——每个态标签处的曲面能是该标签所载双电子积分值的函数。 -/
def SurfaceFromERI {Geom ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ERISYM.Quartet ι)) (μ : Measure X) (χ : ι → X → ℝ)
    (Φ : Geom → ℝ → ℝ) : Prop :=
  ∀ (R : Geom) (q : ERISYM.Quartet ι), BO.surface M R q = ⟨Φ R (ERISYM.eri μ χ q)⟩

/-- **BP-4a (explicit hypothesis).** The nonadiabatic coupling magnitudes are orbit-invariant,
i.e. they also factor through the ERI data of the relabelled states.

显式假设：非绝热耦合模长在标签重标号下不变（同样经由双电子积分数据因子化）。 -/
def CouplingOrbitInvariant {Geom S : Type*} (M : BO.Model Geom S) (σ : S → S) : Prop :=
  ∀ (R : Geom) (n m : S),
    (M.couplingMagnitude R (σ n) (σ m)).val = (M.couplingMagnitude R n m).val

/-- **BP-4b (explicit hypothesis).** The relevance selection of the left model is orbit-invariant.

显式假设：左侧模型的“相关态”选择在标签重标号下不变。 -/
def RelevanceOrbitInvariant {Geom S : Type*} (M : BO.Model Geom S) (σ : S → S) : Prop :=
  ∀ (R : Geom) (n m : S), M.relevant R (σ n) (σ m) ↔ M.relevant R n m

/-- **BP-5 (admissible bridge, kept as a definition, not as an assumption).** The electronic
energy is the diagonal Coulomb integral of the state's own charge distribution and the nuclear
repulsion is switched off, so that the left gap is a *difference* of right-hand values.

可接受的桥（定义而非假设）：电子能取该态自身电荷分布的对角库仑积分、核排斥置零，
于是左侧能隙成为右侧数值之差（而不是与某个积分值相等）。 -/
def EnergyIsDiagonalERI {Geom ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (M : BO.Model Geom (ι × ι)) (μ : Measure X) (χ : ι → X → ℝ) : Prop :=
  ∀ (R : Geom) (a : ι × ι),
    M.energy R a = ⟨ERISYM.eri μ χ (a, a)⟩ ∧ (M.repulsion R).val = 0

/-! ## Concrete data -/

/-- A concrete clamped-nuclei model on four labels: the electronic energy is injective on
`Bool × Bool`, the coupling vanishes, so the single-surface domain is nonempty.

四标签的具体固定核模型：电子能在 `Bool × Bool` 上取四个不同值、耦合恒为零。 -/
def demoModel : BO.Model Unit (Bool × Bool) where
  energy := fun _ s =>
    ⟨(if s.1 then (2 : ℝ) else 0) + (if s.2 then (1 : ℝ) else 0)⟩
  repulsion := fun _ => ⟨0⟩
  couplingMagnitude := fun _ _ _ => ⟨0⟩
  mass := ⟨1⟩
  hbar := ⟨0⟩
  relevant := fun _ _ _ => True

/-- The clamped-nuclei model manufactured from ERI data: electronic energy `= (aa|aa)`,
zero nuclear repulsion, zero coupling. This is the concrete realisation of `BP-5`.

由双电子积分数据制造的固定核模型：电子能取 `(aa|aa)`、核排斥与耦合为零。 -/
noncomputable def eriModel {ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (χ : ι → X → ℝ) : BO.Model Unit (ι × ι) where
  energy := fun _ a => ⟨ERISYM.eri μ χ (a, a)⟩
  repulsion := fun _ => ⟨0⟩
  couplingMagnitude := fun _ _ _ => ⟨0⟩
  mass := ⟨1⟩
  hbar := ⟨0⟩
  relevant := fun _ _ _ => True

/-- The degenerate clamped-nuclei model with constant zero energies: every gap vanishes. -/
def zeroModel (Geom S : Type*) : BO.Model Geom S where
  energy := fun _ _ => ⟨0⟩
  repulsion := fun _ => ⟨0⟩
  couplingMagnitude := fun _ _ _ => ⟨0⟩
  mass := ⟨1⟩
  hbar := ⟨0⟩
  relevant := fun _ _ _ => True

/-- The slot swap of a quartet: exchange the two “electron” labels. -/
def swapSlots {ι : Type*} (q : ERISYM.Quartet ι) : ERISYM.Quartet ι := (q.2, q.1)

/-- A group element acting by scalar multiplication, packaged as a permutation of the carrier
(so that the left-side relabelling lemma applies).

把群作用元打包成载体的置换，以便套用左侧的重标号引理。 -/
def smulPerm {G α : Type*} [Group G] [MulAction G α] (g : G) : Equiv.Perm α where
  toFun := fun x => g • x
  invFun := fun x => g⁻¹ • x
  left_inv := by intro x; simp
  right_inv := by intro x; simp

end ChemRelation