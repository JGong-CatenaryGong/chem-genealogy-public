/-
  Theory TH-000081 — Alternant-Hydrocarbon Orbital Pairing Theorem (ALTPT)
  交替烃轨道配对定理 — 代数核心 / Algebraic core.

  中文：本模块证明配对定理的代数机制。二部符号矩阵 $D$（在 A 上取 $+1$、
  在 B 上取 $-1$）满足 $DHD=\alpha\mathbf{1}-\beta A=H(\alpha,-\beta)$，其中
  $H(\alpha,\beta)=\alpha\mathbf{1}+\beta A$ 是统一 Hückel 矩阵。由此系数
  向量在 $r\in B$ 上反号后，能量从 $E$ 变为 $2\alpha-E$；这是关于 $\alpha$
  的反射。等价地，$\lambda$ 能级成对为 $(\alpha+\lambda\beta,\alpha-\lambda\beta)$。

  English: This module proves the algebraic mechanism of the pairing theorem.
  The bipartition sign matrix $D$ ($+1$ on A, $-1$ on B) satisfies
  $DHD=\alpha\mathbf{1}-\beta A=H(\alpha,-\beta)$, where
  $H(\alpha,\beta)=\alpha\mathbf{1}+\beta A$ is the uniform Hückel matrix.
  Consequently, flipping the sign of the coefficients on $B$ reflects the energy
  $E$ to $2\alpha-E$; this is a reflection about $\alpha$.  Equivalently, the
  $\lambda$ levels pair as $(\alpha+\lambda\beta,\alpha-\lambda\beta)$.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

namespace ALTPT

open Matrix
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The bipartition sign is a bond-flipping sign -/

/-- The sign function satisfies $d_r^2=1$ on every atom. -/
theorem signOn_sq (F : AlternantFramework V) (i : V) : signOn F i * signOn F i = 1 := by
  unfold signOn
  split <;> norm_num

/-- The sign function flips sign across every bond: $d_i d_j=-1$ whenever
`i` and `j` are bonded. -/
theorem signOn_mul_of_bond (F : AlternantFramework V) {i j : V} (hb : F.bond i j) :
    signOn F i * signOn F j = -1 := by
  unfold signOn
  have h := F.bond_cross hb
  cases hi : F.side i <;> cases hj : F.side j <;> simp_all

/-- The bipartition sign `signOn` is a bond sign in the sense of
`ALTPT.IsBondSign`. -/
theorem signMatrix_isBondSign (F : AlternantFramework V) : IsBondSign F (signOn F) :=
  ⟨signOn_sq F, fun _ _ hb => signOn_mul_of_bond F hb⟩

/-! ### Diagonal matrices built from a bond sign -/

/-- A diagonal matrix whose entries square to one is an involution. -/
theorem diagonal_diag_sq (d : V → ℝ) (hd : ∀ i, d i * d i = 1) :
    diagonal d * diagonal d = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [hd]
  · simp [hij]

/-- Multiplication by the diagonal matrix of a bond sign preserves the
coefficient vector after two applications. -/
theorem diagonal_mulVec_involutive (d : V → ℝ) (hd : ∀ i, d i * d i = 1) (v : V → ℝ) :
    diagonal d *ᵥ (diagonal d *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, diagonal_diag_sq d hd, Matrix.one_mulVec]

/-- **Diagonal conjugation of the Hückel matrix.**  If $d$ is a bond sign
(`IsBondSign`), then conjugating the uniform Hückel matrix by `diagonal d`
replaces $\beta$ by $-\beta$:
$$\operatorname{diag}(d)\,H(\alpha,\beta)\,\operatorname{diag}(d)=H(\alpha,-\beta).$$
This is the algebraic heart of the alternant pairing theorem. -/
theorem diagonal_conj_huckel (F : AlternantFramework V) (d : V → ℝ)
    (hd : IsBondSign F d) (α β : ℝ) :
    diagonal d * huckelMatrix F α β * diagonal d = huckelMatrix F α (-β) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [huckelMatrix_apply, huckelMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
    calc (d i * α) * d i = α * (d i * d i) := by ring
      _ = α := by rw [hd.1 i]; ring
  · by_cases hb : F.bond i j
    · simp [hij, hb]
      calc (d i * β) * d j = β * (d i * d j) := by ring
        _ = -β := by rw [hd.2 hb]; ring
    · simp [hij, hb]

/-! ### The Hückel matrix at `-β` and conjugation by the sign matrix -/

/-- The Hückel matrix at $-\beta$ is the reflection of the Hückel matrix at
$\beta$ about $\alpha$:
$$H(\alpha,-\beta)=2\alpha\,\mathbf{1}-H(\alpha,\beta).$$
Equivalently, every matrix entry except the bond integral is unchanged, and the
bond integral changes sign. -/
theorem hneg (F : AlternantFramework V) (α β : ℝ) :
    huckelMatrix F α (-β) = (2 * α) • (1 : Matrix V V ℝ) - huckelMatrix F α β := by
  ext i j
  rw [huckelMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
    ring
  · by_cases hb : F.bond i j <;> simp [hij, hb]

/-- **Conjugation by the bipartition sign matrix.**  With $D$ the diagonal sign
matrix of the alternant framework,
$$D\,H(\alpha,\beta)\,D = H(\alpha,-\beta).$$ -/
theorem hconj (F : AlternantFramework V) (α β : ℝ) :
    signMatrix F * huckelMatrix F α β * signMatrix F = huckelMatrix F α (-β) := by
  simpa [signMatrix] using
    diagonal_conj_huckel F (signOn F) (signMatrix_isBondSign F) α β

/-- The sign matrix is an involution: $D^2=\mathbf{1}$. -/
theorem signMatrix_mul_self (F : AlternantFramework V) :
    signMatrix F * signMatrix F = 1 := by
  simpa [signMatrix] using diagonal_diag_sq (signOn F) (signOn_sq F)

/-- Multiplication by the sign matrix is an involution on coefficient vectors:
$D(Dc)=c$. -/
theorem signMatrix_mulVec_involutive (F : AlternantFramework V) (c : V → ℝ) :
    signMatrix F *ᵥ (signMatrix F *ᵥ c) = c := by
  simpa [signMatrix] using diagonal_mulVec_involutive (signOn F) (signOn_sq F) c

/-- **The paired coefficients.**  The coefficient vector $c'=Dc$ has entries
$$c'_r=\begin{cases}c_r, & r\in A,\\ -c_r, & r\in B,\end{cases}$$
i.e. exactly the sign reversal on subset B stated in the Theory Card. -/
theorem signMatrix_mulVec_apply (F : AlternantFramework V) (c : V → ℝ) (i : V) :
    (signMatrix F *ᵥ c) i = if F.side i = true then c i else -c i := by
  have hdiag : (signMatrix F *ᵥ c) i = signOn F i * c i := by
    rw [signMatrix]
    simp only [Matrix.mulVec, Matrix.diagonal_apply, dotProduct]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg (Ne.symm hj)]
      simp
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hdiag]
  unfold signOn
  by_cases h : F.side i = true <;> simp [h]

/-! ### The orbital pairing theorem -/

/-- From the conjugation identity, the sign matrix satisfies
$H(\alpha,\beta)D = D\,H(\alpha,-\beta)$. -/
theorem mul_signMatrix_eq (F : AlternantFramework V) (α β : ℝ) :
    huckelMatrix F α β * signMatrix F = signMatrix F * huckelMatrix F α (-β) := by
  have h := congrArg (fun M => signMatrix F * M) (hconj F α β)
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, signMatrix_mul_self, Matrix.one_mul] at h

/-- **Coefficient pairing at the level of energies.**  If the coefficient vector
$c$ satisfies the LCAO orbital equation at energy $E$,
$H(\alpha,\beta)c=Ec$, then its sign reversal $Dc$ satisfies the orbital
equation at the reflected energy $2\alpha-E$. -/
theorem orbital_pairing_energy (F : AlternantFramework V) (α β E : ℝ) (c : V → ℝ)
    (hc : huckelMatrix F α β *ᵥ c = E • c) :
    huckelMatrix F α β *ᵥ (signMatrix F *ᵥ c) = (2 * α - E) • (signMatrix F *ᵥ c) := by
  have h1 : huckelMatrix F α β *ᵥ (signMatrix F *ᵥ c)
      = (huckelMatrix F α β * signMatrix F) *ᵥ c := by
    rw [Matrix.mulVec_mulVec]
  rw [h1, mul_signMatrix_eq F α β]
  rw [← Matrix.mulVec_mulVec]
  have h2 : huckelMatrix F α (-β) *ᵥ c = (2 * α - E) • c := by
    rw [hneg F α β, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hc, ← sub_smul]
  rw [h2, Matrix.mulVec_smul]

/-- **The pairing is an equivalence of orbital spaces.**  For every coefficient
vector $c$, the orbital equation at energy $E$ holds if and only if the sign
reversal $Dc$ satisfies the orbital equation at $2\alpha-E$.  Because $D^2=1$,
this is a bijection between the two solution spaces. -/
theorem orbital_pairing_iff_energy (F : AlternantFramework V) (α β E : ℝ) (c : V → ℝ) :
    huckelMatrix F α β *ᵥ c = E • c ↔
      huckelMatrix F α β *ᵥ (signMatrix F *ᵥ c) = (2 * α - E) • (signMatrix F *ᵥ c) := by
  constructor
  · intro h
    exact orbital_pairing_energy F α β E c h
  · intro h
    have h' := orbital_pairing_energy F α β (2 * α - E) (signMatrix F *ᵥ c) h
    have hD := signMatrix_mulVec_involutive F c
    have hsc : 2 * α - (2 * α - E) = E := by ring
    rw [hD, hsc] at h'
    exact h'

/-- **Alternant orbital pairing theorem (card form, coefficients).**
Let the conjugated atoms be partitioned into A and B with every bond joining A
to B, and let $H(\alpha,\beta)=\alpha\mathbf{1}+\beta A$ be the uniform Hückel
matrix with zero overlap.  If the coefficients $c_r$ satisfy the orbital
equation at $E=\alpha+\lambda\beta$, then the coefficients
$c'_r=c_r$ on A and $c'_r=-c_r$ on B satisfy the orbital equation at
$E'=\alpha-\lambda\beta$. -/
theorem orbital_pairing (F : AlternantFramework V) (α β lam : ℝ) (c : V → ℝ)
    (hc : huckelMatrix F α β *ᵥ c = (α + lam * β) • c) :
    huckelMatrix F α β *ᵥ (signMatrix F *ᵥ c) = (α - lam * β) • (signMatrix F *ᵥ c) := by
  have h := orbital_pairing_energy F α β (α + lam * β) c hc
  have hsc : 2 * α - (α + lam * β) = α - lam * β := by ring
  rwa [hsc] at h

/-- **Card form of the pairing equivalence**: the coefficient equation at
$E=\alpha+\lambda\beta$ holds if and only if the sign-reversed coefficients
satisfy it at $E'=\alpha-\lambda\beta$. -/
theorem orbital_pairing_iff (F : AlternantFramework V) (α β lam : ℝ) (c : V → ℝ) :
    huckelMatrix F α β *ᵥ c = (α + lam * β) • c ↔
      huckelMatrix F α β *ᵥ (signMatrix F *ᵥ c) = (α - lam * β) • (signMatrix F *ᵥ c) := by
  have h := orbital_pairing_iff_energy F α β (α + lam * β) c
  have hsc : 2 * α - (α + lam * β) = α - lam * β := by ring
  rwa [hsc] at h

/-- **Nontrivial orbitals pair up.**  A nonzero coefficient vector solving the
orbital equation at energy $E$ exists if and only if one exists at the
reflected energy $2\alpha-E$.  The witness map is $c\mapsto Dc$, and it
preserves nonvanishing because $D$ is an involution. -/
theorem exists_nontrivial_orbital_pairing (F : AlternantFramework V) (α β E : ℝ) :
    HasNontrivialOrbital F α β E ↔ HasNontrivialOrbital F α β (2 * α - E) := by
  constructor
  · rintro ⟨c, hc, hE⟩
    refine ⟨signMatrix F *ᵥ c, ?_, (orbital_pairing_iff_energy F α β E c).mp hE⟩
    intro hzero
    apply hc
    have h := congrArg (fun v => signMatrix F *ᵥ v) hzero
    simpa [signMatrix_mulVec_involutive F c] using h
  · rintro ⟨c, hc, hE⟩
    have hEq := (orbital_pairing_iff_energy F α β (2 * α - E) c).mp hE
    have hsc : 2 * α - (2 * α - E) = E := by ring
    rw [hsc] at hEq
    refine ⟨signMatrix F *ᵥ c, ?_, hEq⟩
    intro hzero
    apply hc
    have h := congrArg (fun v => signMatrix F *ᵥ v) hzero
    simpa [signMatrix_mulVec_involutive F c] using h

/-! ### Spectral pairing of the secular determinant -/

/-- The square of the determinant of the sign matrix is one. -/
theorem signMatrix_det_mul_self (F : AlternantFramework V) :
    (signMatrix F).det * (signMatrix F).det = 1 := by
  rw [← Matrix.det_mul, signMatrix_mul_self, Matrix.det_one]

/-- Conjugation by the sign matrix leaves the determinant unchanged. -/
theorem det_signMatrix_conj (F : AlternantFramework V) (M : Matrix V V ℝ) :
    (signMatrix F * M * signMatrix F).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have h := signMatrix_det_mul_self F
  calc (signMatrix F).det * M.det * (signMatrix F).det
      = ((signMatrix F).det * (signMatrix F).det) * M.det := by ring
    _ = M.det := by rw [h, one_mul]

/-- Conjugation by the sign matrix leaves the zero-overlap secular determinant
unchanged at every energy. -/
theorem secDet_signMatrix_conj (F : AlternantFramework V)
    (M : Matrix V V ℝ) (E : ℝ) :
    secDet (signMatrix F * M * signMatrix F) E = secDet M E := by
  unfold secDet
  have hm : signMatrix F * (M - E • (1 : Matrix V V ℝ)) * signMatrix F
      = signMatrix F * M * signMatrix F - E • (1 : Matrix V V ℝ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, signMatrix_mul_self]
  rw [← hm]
  exact det_signMatrix_conj F (M - E • (1 : Matrix V V ℝ))

/-- The secular determinant of $H(\alpha,-\beta)$ agrees with that of
$H(\alpha,\beta)$ at every energy. -/
theorem secDet_huckel_neg_beta (F : AlternantFramework V) (α β E : ℝ) :
    secDet (huckelMatrix F α (-β)) E = secDet (huckelMatrix F α β) E := by
  rw [← hconj F α β]
  exact secDet_signMatrix_conj F (huckelMatrix F α β) E

/-- **Reflection symmetry of the secular determinant.**
$$\det\bigl(H(\alpha,\beta)-(\alpha-\lambda\beta)\mathbf{1}\bigr)
  =(-1)^{|V|}\det\bigl(H(\alpha,\beta)-(\alpha+\lambda\beta)\mathbf{1}\bigr).$$
The exponent is the number of conjugated atoms.  For the zero set this means the
$\pi$ orbital energies are symmetric about $\alpha$. -/
theorem secDet_reflection (F : AlternantFramework V) (α β lam : ℝ) :
    secDet (huckelMatrix F α β) (α - lam * β)
      = (-1 : ℝ) ^ Fintype.card V * secDet (huckelMatrix F α β) (α + lam * β) := by
  rw [← secDet_huckel_neg_beta F α β (α - lam * β)]
  unfold secDet
  have hmat : huckelMatrix F α (-β) - (α - lam * β) • (1 : Matrix V V ℝ)
      = - (huckelMatrix F α β - (α + lam * β) • (1 : Matrix V V ℝ)) := by
    rw [hneg F α β]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
      ring
    · simp [hij]
  rw [hmat, Matrix.det_neg]

/-- **π-energy pairing theorem.**  If $E=\alpha+\lambda\beta$ is a $\pi$ orbital
energy (a root of the zero-overlap secular determinant), then
$E'=\alpha-\lambda\beta$ is also a $\pi$ orbital energy, and conversely.  Hence
nonzero $\lambda$ levels occur in pairs symmetric about $\alpha$; a $\lambda=0$
level is fixed by the pairing. -/
theorem piEnergy_pairing (F : AlternantFramework V) (α β lam : ℝ) :
    IsPiEnergy F α β (α + lam * β) ↔ IsPiEnergy F α β (α - lam * β) := by
  unfold IsPiEnergy IsSecularRoot
  rw [secDet_reflection F α β lam]
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))

/-- A nonzero $\lambda$ with nonzero bond integral gives two distinct paired
levels: $\alpha+\lambda\beta\ne\alpha-\lambda\beta$. -/
theorem paired_levels_ne (F : AlternantFramework V) (α β lam : ℝ)
    (h : lam * β ≠ 0) : α + lam * β ≠ α - lam * β := by
  intro hEq
  apply h
  linarith

/-- The pairing fixes exactly the levels with $\lambda\beta=0$; in particular
every $\lambda=0$ level is self-paired. -/
theorem pairing_fixed_iff (F : AlternantFramework V) (α β lam : ℝ) :
    α + lam * β = α - lam * β ↔ lam * β = 0 := by
  constructor <;> intro h <;> linarith

/-! ### Consistency with the Hückel matrix structure -/

/-- The uniform Hückel matrix is the sum of the site-energy term and the
bond-adjacency term: $H=\alpha\mathbf{1}+\beta A$. -/
theorem huckelMatrix_eq_alpha_one_add_beta_bondAdjacency (F : AlternantFramework V)
    (α β : ℝ) :
    huckelMatrix F α β = α • (1 : Matrix V V ℝ) + β • bondAdjacency F := by
  ext i j
  rw [huckelMatrix_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, bondAdjacency_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hb : F.bond i j <;> simp [hij, hb]

/-- The uniform Hückel matrix is symmetric, because the bond relation is
undirected and the site and bond parameters are uniform. -/
theorem huckelMatrix_transpose (F : AlternantFramework V) (α β : ℝ) :
    (huckelMatrix F α β)ᵀ = huckelMatrix F α β := by
  ext i j
  rw [Matrix.transpose_apply, huckelMatrix_apply, huckelMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : ¬ j = i := fun h => hij h.symm
    by_cases hb : F.bond i j
    · have hb' : F.bond j i := F.bond_symm hb
      simp [hij, hji, hb, hb']
    · have hb' : ¬ F.bond j i := fun h => hb (F.bond_symm h)
      simp [hij, hji, hb, hb']

/-- The Hückel matrix is a symmetric matrix. -/
theorem huckelMatrix_isSymm (F : AlternantFramework V) (α β : ℝ) :
    (huckelMatrix F α β).IsSymm :=
  huckelMatrix_transpose F α β

/-! ### Determinant roots versus nontrivial orbital vectors -/

/-- A matrix has zero determinant exactly when it annihilates a nonzero vector.
This is the standard linear-algebra bridge between the secular determinant and
the existence of a nontrivial LCAO coefficient vector. -/
theorem isSecularRoot_iff_exists_nontrivial (M : Matrix V V ℝ) (E : ℝ) :
    IsSecularRoot M E ↔ ∃ c : V → ℝ, c ≠ 0 ∧ M *ᵥ c = E • c := by
  unfold IsSecularRoot secDet
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨c, hc, hmul⟩
    refine ⟨c, hc, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact sub_eq_zero.mp hmul
  · rintro ⟨c, hc, hmul⟩
    refine ⟨c, hc, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact sub_eq_zero.mpr hmul

/-- The determinant-level and vector-level notions of a $\pi$ orbital energy
agree: `IsPiEnergy` holds exactly when a nonzero LCAO coefficient vector solves
the orbital equation. -/
theorem isPiEnergy_iff_exists_nontrivialOrbital (F : AlternantFramework V)
    (α β E : ℝ) :
    IsPiEnergy F α β E ↔ HasNontrivialOrbital F α β E :=
  isSecularRoot_iff_exists_nontrivial (huckelMatrix F α β) E

end

end ALTPT
