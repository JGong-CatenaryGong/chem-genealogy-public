/-
  Proof of the conditional composition between TH-000053 and TH-000218.

  The quantitative content is: on an admissible integer interval `[M, M + 1]`,
  the exact Kohn–Sham fractional-charge affine law from TH-000218 interpolates
  the exact energies at the endpoints; the Hartree–Fock variational upper bounds
  from TH-000053 at those two endpoint systems then bound the fractional-charge
  exact energy by the same convex interpolation of the two HF energies.
  The identification of the endpoint exact energies is `bridgePremise`.

  此处证明 TH-000053 与 TH-000218 之间的条件组合关系：在可容许整数区间
  `[M, M + 1]` 上，右工件的精确 Kohn–Sham 分数电荷仿射律插值端点精确能量，
  左工件在两个端点体系上的 Hartree–Fock 变分上界因而把分数电荷精确能量界在
  两个 HF 能量的同一凸插值之下。端点精确能量的识别由 `bridgePremise` 给出。
-/
import Definitions

namespace ChemRelation

open ChemLean.KSIPT

/-- **Main relation theorem.**  On an admissible integer interval `M`, if the
    left exact energies at the endpoints agree with the right exact energy
    profile at the integer electron numbers `M` and `M + 1`, then:
    1. the exact HOMO/ionization law holds at `M + 1`;
    2. the HF variational upper bound holds at both endpoints;
    3. the exact fractional-charge energy `S.energy (M + δ)` is bounded above
       by the convex interpolation of the two endpoint HF energies;
    4. if both endpoint correlation energies vanish, the bound becomes an
       equality.

    **主关系定理。** 在可容许整数区间 `M` 上，若左右端点处左工件的精确能量与右
    工件在整数电子数 `M`、`M + 1` 处的精确能量曲线一致，则：
    (1) 上端整数 `M + 1` 处精确 HOMO/电离势定律成立；
    (2) 两个端点处 HF 变分上界成立；
    (3) 分数电荷精确能量 `S.energy (M + δ)` 被两个端点 HF 能量的凸插值界住；
    (4) 两端点相关能均为零时，该上界取等号。 -/
theorem result {State₀ State₁ : Type*}
    (S : ExactKSModel)
    (V₀ : HFSCF.HFRayleigh State₀) (V₁ : HFSCF.HFRayleigh State₁)
    {M : ℤ} (hM : ExactKSModel.IntervalAdmissible S M)
    (hbridge : bridgePremise S V₀ V₁ M)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ResultStatement S V₀ V₁ M δ := by
  have hGM : S.GroundState M := hM.1
  have hGM1 : S.GroundState (M + 1) := hM.2.1
  -- Exact HOMO/ionization law at N = M + 1, using GroundState (M+1) and GroundState M.
  have hGM' : S.GroundState ((M + 1) - 1) := by
    simpa using hGM
  have h_homo := ExactKSModel.homo_ionization S (N := M + 1) hGM1 hGM'
  have h_homo' :
      -S.homoEnergy (M + 1) =
          S.energy (M : ℝ) - S.energy (((M + 1 : ℤ)) : ℝ) ∧
        S.energy (M : ℝ) - S.energy (((M + 1 : ℤ)) : ℝ) =
            S.ionizationEnergy (M + 1) ∧
        0 < S.ionizationEnergy (M + 1) := by
    simpa [Int.cast_add, Int.cast_sub, Int.cast_one, add_comm, add_left_comm,
      add_assoc] using h_homo
  -- HF upper bounds transferred through the endpoint bridge.
  have hbounds :
      S.energy (M : ℝ) ≤ V₀.EHF ∧
        S.energy (((M + 1 : ℤ)) : ℝ) ≤ V₁.EHF :=
    hf_bound_of_bridge hbridge
  -- Fractional-charge affine law from the right artifact.
  have haff := ExactKSModel.energy_affine_of_admissible S hM hδ0 hδ1
  -- Convex combination of endpoint upper bounds.
  have hineq : S.energy ((M : ℝ) + δ) ≤ hfInterpolation V₀ V₁ δ := by
    unfold hfInterpolation
    rw [haff]
    have h1δ : 0 ≤ 1 - δ := by linarith
    have hleft : (1 - δ) * S.energy (M : ℝ) ≤ (1 - δ) * V₀.EHF :=
      mul_le_mul_of_nonneg_left hbounds.1 h1δ
    have hright : δ * S.energy (((M + 1 : ℤ)) : ℝ) ≤ δ * V₁.EHF :=
      mul_le_mul_of_nonneg_left hbounds.2 hδ0
    linarith
  -- Equality when both endpoint correlation energies vanish.
  have heq :
      V₀.correlationEnergy = 0 → V₁.correlationEnergy = 0 →
        S.energy ((M : ℝ) + δ) = hfInterpolation V₀ V₁ δ := by
    intro hc0 hc1
    unfold hfInterpolation
    rw [haff]
    have hc0' : V₀.EHF = V₀.Eexact :=
      (HFSCF.HFRayleigh.correlationEnergy_eq_zero_iff V₀).mp hc0
    have hc1' : V₁.EHF = V₁.Eexact :=
      (HFSCF.HFRayleigh.correlationEnergy_eq_zero_iff V₁).mp hc1
    rw [hc0', hc1', bridgePremise_left hbridge, bridgePremise_right hbridge]
  exact ⟨h_homo', hbounds, hineq, heq⟩

end ChemRelation
