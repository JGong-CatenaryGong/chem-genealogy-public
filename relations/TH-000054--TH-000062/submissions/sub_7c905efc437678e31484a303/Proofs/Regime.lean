/-
  ChemRelation — Proofs/Regime.lean
  The symmetric (homonuclear) two-AO diatomic: the regime in which the left theory's bond order
  is an exact Mulliken quantity.

  【中文】对称（同核）双轨道双原子机制：左端的键级在此机制下恰为一个 Mulliken 量。

  1. The secular equation of the symmetric problem factors into a sum and a difference
     equation (`secular_symmetric`); with $b<as$ every solution is symmetric or antisymmetric
     (`secular_pattern`), and a normalized solution is classified by its energy
     (`secular_classification`).
  2. With BP-ORDER ($b<as$) and BP-LOWER ($E_0<E_1$) the orbital labelled bonding is the
     symmetric one and the orbital labelled antibonding the antisymmetric one
     (`pattern_of_bonding_lower`).
  3. From the right theory's normalization premise alone,
     $(PS)_{01}=\frac12(n_b-n_a)$, $N_\mu=\frac12N$ and
     $q=\frac{s\,n_b}{1+s}-\frac{s\,n_a}{1-s}$
     (`psOffDiagonal_symmetric_antisymmetric`, `grossPopulation_symmetric_antisymmetric`,
     `overlapPopulation_symmetric_antisymmetric`), here using the accepted
     `Mulliken.psDiagonalOf_eq_grossPopulationBasisOf`.
-/
import Proofs.Composition
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace ChemRelation

open Finset

/-- The secular equation of the symmetric two-AO model: the sum and the difference of its two
rows factorize. -/
theorem secular_symmetric {a b s E : ℝ} {c : Fin 2 → ℝ}
    (h : LCAO.Secular (symH a b) (symS s) E c) :
    (c 0 + c 1) * (a + b - E * (1 + s)) = 0 ∧ (c 0 - c 1) * (a - b - E * (1 - s)) = 0 := by
  have h0 := h 0
  have h1 := h 1
  norm_num [LCAO.residual, symH, symS, Fin.sum_univ_two] at h0 h1
  constructor <;> nlinarith

/-- Every solution of a symmetric secular problem with $b < a s$ is symmetric or antisymmetric. -/
theorem secular_pattern {a b s E : ℝ} {c : Fin 2 → ℝ} (hord : b < a * s)
    (h : LCAO.Secular (symH a b) (symS s) E c) : c 1 = c 0 ∨ c 1 = -c 0 := by
  obtain ⟨h1, h2⟩ := secular_symmetric h
  by_cases hp : c 0 + c 1 = 0
  · right; linarith
  by_cases hm : c 0 - c 1 = 0
  · left; linarith
  rw [mul_eq_zero] at h1 h2
  have e1 : a + b - E * (1 + s) = 0 := by
    rcases h1 with h1 | h1
    · exact absurd h1 hp
    · exact h1
  have e2 : a - b - E * (1 - s) = 0 := by
    rcases h2 with h2 | h2
    · exact absurd h2 hm
    · exact h2
  have hE : E = a := by linarith
  have hEs : E * s = b := by linarith
  rw [hE] at hEs
  linarith

theorem norm_symmetric_pos {s t : ℝ} (h : 2 * t * t * (1 + s) = 1) : t ≠ 0 ∧ 0 < 1 + s := by
  constructor
  · intro h0
    rw [h0] at h
    norm_num at h
  · by_contra hle
    have hnn : 0 ≤ t * t := mul_self_nonneg t
    have : 2 * t * t * (1 + s) ≤ 0 := by nlinarith
    linarith

theorem norm_antisymmetric_pos {s u : ℝ} (h : 2 * u * u * (1 - s) = 1) : u ≠ 0 ∧ 0 < 1 - s := by
  constructor
  · intro h0
    rw [h0] at h
    norm_num at h
  · by_contra hle
    have hnn : 0 ≤ u * u := mul_self_nonneg u
    have : 2 * u * u * (1 - s) ≤ 0 := by nlinarith
    linarith

/-- Normalization of a symmetric coefficient column $(t,t)$. -/
theorem norm_symmetric {s t : ℝ} (c : Fin 2 → ℝ) (hc : ∀ μ, c μ = t)
    (hn : ∑ μ, ∑ ν, c μ * c ν * symS s μ ν = 1) : 2 * t * t * (1 + s) = 1 := by
  norm_num [Fin.sum_univ_two, symS] at hn
  rw [hc 0, hc 1] at hn
  nlinarith

/-- Normalization of an antisymmetric coefficient column $(u,-u)$. -/
theorem norm_antisymmetric {s u : ℝ} (c : Fin 2 → ℝ) (hc0 : c 0 = u) (hc1 : c 1 = -u)
    (hn : ∑ μ, ∑ ν, c μ * c ν * symS s μ ν = 1) : 2 * u * u * (1 - s) = 1 := by
  norm_num [Fin.sum_univ_two, symS] at hn
  rw [hc0, hc1] at hn
  nlinarith

/-- Classification of the normalized solutions of a non-degenerate symmetric secular problem:
a solution is symmetric with energy $E(1+s)=a+b$ below $a$, or antisymmetric with energy
$E(1-s)=a-b$ above $a$. -/
theorem secular_classification {a b s E : ℝ} {c : Fin 2 → ℝ} (hord : b < a * s)
    (h : LCAO.Secular (symH a b) (symS s) E c)
    (hn : ∑ μ, ∑ ν, c μ * c ν * symS s μ ν = 1) :
    (c 1 = c 0 ∧ E * (1 + s) = a + b ∧ E < a ∧ 0 < 1 + s) ∨
      (c 1 = -c 0 ∧ E * (1 - s) = a - b ∧ a < E ∧ 0 < 1 - s) := by
  obtain ⟨h1, h2⟩ := secular_symmetric h
  rw [mul_eq_zero] at h1 h2
  rcases secular_pattern hord h with hs | hs
  · left
    have hsymm : ∀ μ, c μ = c 0 := by
      intro μ
      fin_cases μ
      · rfl
      · show c 1 = c 0
        exact hs
    have hn' : 2 * c 0 * c 0 * (1 + s) = 1 := norm_symmetric c hsymm hn
    obtain ⟨hne, hp⟩ := norm_symmetric_pos hn'
    have hfac : a + b - E * (1 + s) = 0 := by
      rcases h1 with h1 | h1
      · exfalso
        apply hne
        rw [hs] at h1
        linarith
      · exact h1
    have h3 : E * (1 + s) < a * (1 + s) := by nlinarith
    exact ⟨hs, by linarith, lt_of_mul_lt_mul_right h3 hp.le, hp⟩
  · right
    have hn' : 2 * c 0 * c 0 * (1 - s) = 1 :=
      norm_antisymmetric c rfl hs hn
    obtain ⟨hne, hp⟩ := norm_antisymmetric_pos hn'
    have hfac : a - b - E * (1 - s) = 0 := by
      rcases h2 with h2 | h2
      · exfalso
        apply hne
        rw [hs] at h2
        linarith
      · exact h2
    have h3 : a * (1 - s) < E * (1 - s) := by nlinarith
    exact ⟨hs, by linarith, lt_of_mul_lt_mul_right h3 hp.le, hp⟩

/-- The left theory's secular equation and the two regime premises force the spatial pattern of
the labelled orbitals: the orbital labelled bonding is symmetric, the one labelled antibonding
is antisymmetric. -/
theorem pattern_of_bonding_lower {a b s : ℝ} {energy : Fin 2 → ℝ} {coeff : Fin 2 → Fin 2 → ℝ}
    (hb : LCAO.Secular (symH a b) (symS s) (energy 0) (fun μ => coeff μ 0))
    (ha : LCAO.Secular (symH a b) (symS s) (energy 1) (fun μ => coeff μ 1))
    (hn : ∀ i, ∑ μ, ∑ ν, coeff μ i * coeff ν i * symS s μ ν = 1)
    (hord : b < a * s) (hlow : energy 0 < energy 1) :
    (∀ μ, coeff μ 0 = coeff 0 0) ∧ coeff 1 1 = -coeff 0 1 := by
  have kb := secular_classification (c := fun μ => coeff μ 0) hord hb (hn 0)
  have ka := secular_classification (c := fun μ => coeff μ 1) hord ha (hn 1)
  rcases kb with ⟨hs, hEb, hEb', hp⟩ | ⟨hs, hEb, hEb', hp⟩
  · rcases ka with ⟨hs', hEa, hEa', hp'⟩ | ⟨hs', hEa, hEa', hp'⟩
    · exfalso
      have heq : energy 0 * (1 + s) = energy 1 * (1 + s) := by rw [hEb, hEa]
      have hpos : 0 < (energy 1 - energy 0) * (1 + s) := mul_pos (sub_pos.mpr hlow) hp
      nlinarith
    · exact ⟨fun μ => by
        fin_cases μ
        · rfl
        · show coeff 1 0 = coeff 0 0
          exact hs, hs'⟩
  · rcases ka with ⟨hs', hEa, hEa', hp'⟩ | ⟨hs', hEa, hEa', hp'⟩
    · exfalso
      linarith
    · exfalso
      have heq : energy 0 * (1 - s) = energy 1 * (1 - s) := by rw [hEb, hEa]
      have hpos : 0 < (energy 1 - energy 0) * (1 - s) := mul_pos (sub_pos.mpr hlow) hp
      nlinarith


/-- Electron counts of the diatomic labels: orbital $0$ is the only bonding orbital and orbital
$1$ the only antibonding one; there is no nonbonding orbital. -/
theorem electrons_diatomicLabels (slots : Fin 2 → Bool → Bool) :
    LCAO.electrons diatomicLabels slots .bonding = LCAO.occupation (slots 0) ∧
      LCAO.electrons diatomicLabels slots .antibonding = LCAO.occupation (slots 1) ∧
      LCAO.electrons diatomicLabels slots .nonbonding = 0 := by
  simp [LCAO.electrons, diatomicLabels, Fin.sum_univ_two]

theorem coeff_eq_symmetric_antisymmetric (t u : ℝ) (coeff : Fin 2 → Fin 2 → ℝ)
    (hc0 : ∀ μ, coeff μ 0 = t) (hc1 : coeff 0 1 = u) (hc1' : coeff 1 1 = -u) :
    coeff = fun μ i => if i = 0 then t else if μ = 0 then u else -u := by
  funext μ i
  fin_cases i <;> fin_cases μ <;> simp [hc0 0, hc0 1, hc1, hc1']

theorem occ_eq_pair (ob oa : ℝ) (occ : Fin 2 → ℝ) (ho : occ 0 = ob) (ho' : occ 1 = oa) :
    occ = fun i => if i = 0 then ob else oa := by
  funext i
  fin_cases i <;> simp [ho, ho']

/-- The off-diagonal entry $(PS)_{01}$ of the Mulliken contraction for symmetric / antisymmetric
normalized orbitals is half the difference of the two occupations. -/
theorem psOffDiagonal_symmetric_antisymmetric (s t u ob oa : ℝ) (coeff : Fin 2 → Fin 2 → ℝ)
    (occ : Fin 2 → ℝ) (hc0 : ∀ μ, coeff μ 0 = t) (hc1 : coeff 0 1 = u) (hc1' : coeff 1 1 = -u)
    (ho : occ 0 = ob) (ho' : occ 1 = oa) (hb : 2 * t * t * (1 + s) = 1)
    (ha : 2 * u * u * (1 - s) = 1) :
    psOffDiagonalOf coeff occ (symS s) = (ob - oa) / 2 := by
  rw [coeff_eq_symmetric_antisymmetric t u coeff hc0 hc1 hc1', occ_eq_pair ob oa occ ho ho']
  norm_num [psOffDiagonalOf, Mulliken.densityMatrixOf, Fin.sum_univ_two, symS]
  linear_combination ob / 2 * hb - oa / 2 * ha

/-- The gross population of each atomic orbital is half the electron number: it does not depend
on the difference of the occupations, hence not on the bond order. -/
theorem grossPopulation_symmetric_antisymmetric (s t u ob oa : ℝ) (coeff : Fin 2 → Fin 2 → ℝ)
    (occ : Fin 2 → ℝ) (hc0 : ∀ μ, coeff μ 0 = t) (hc1 : coeff 0 1 = u) (hc1' : coeff 1 1 = -u)
    (ho : occ 0 = ob) (ho' : occ 1 = oa) (hb : 2 * t * t * (1 + s) = 1)
    (ha : 2 * u * u * (1 - s) = 1) (μ : Fin 2) :
    Mulliken.grossPopulationBasisOf coeff occ (symS s) μ = (ob + oa) / 2 := by
  rw [← Mulliken.psDiagonalOf_eq_grossPopulationBasisOf coeff occ (symS s) (symS_symm s) (symS_diag s)]
  rw [coeff_eq_symmetric_antisymmetric t u coeff hc0 hc1 hc1', occ_eq_pair ob oa occ ho ho']
  show (∑ ν, Mulliken.densityMatrixOf _ _ μ ν * symS s ν μ) = _
  fin_cases μ <;>
    norm_num [Mulliken.densityMatrixOf, Fin.sum_univ_two, symS] <;>
    linear_combination ob / 2 * hb + oa / 2 * ha

/-- The Mulliken overlap population of the symmetric diatomic, as a function of the
occupations: $q=s\,n_b/(1+s)-s\,n_a/(1-s)$. -/
theorem overlapPopulation_symmetric_antisymmetric (s t u ob oa : ℝ) (coeff : Fin 2 → Fin 2 → ℝ)
    (occ : Fin 2 → ℝ) (hc0 : ∀ μ, coeff μ 0 = t) (hc1 : coeff 0 1 = u) (hc1' : coeff 1 1 = -u)
    (ho : occ 0 = ob) (ho' : occ 1 = oa) (hb : 2 * t * t * (1 + s) = 1)
    (ha : 2 * u * u * (1 - s) = 1) :
    overlapPopulationOf coeff occ (symS s) = s * ob / (1 + s) - s * oa / (1 - s) := by
  obtain ⟨_, hp⟩ := norm_symmetric_pos hb
  obtain ⟨_, hp'⟩ := norm_antisymmetric_pos ha
  rw [coeff_eq_symmetric_antisymmetric t u coeff hc0 hc1 hc1', occ_eq_pair ob oa occ ho ho']
  unfold overlapPopulationOf
  norm_num [Mulliken.densityMatrixOf, Fin.sum_univ_two, symS]
  have e1 : s * ob / (1 + s) = 2 * s * ob * t * t := by
    rw [div_eq_iff (ne_of_gt hp)]
    linear_combination (0 - s * ob) * hb
  have e2 : s * oa / (1 - s) = 2 * s * oa * u * u := by
    rw [div_eq_iff (ne_of_gt hp')]
    linear_combination (0 - s * oa) * ha
  rw [e1, e2]
  ring


/-! ### The regime statements on `ChemRelation.SymDiatomic` / 机制结构上的结论 -/

variable {Atom : Type*} [Fintype Atom] [DecidableEq Atom]

/-- BP-ORDER and BP-LOWER together with the left theory's secular equation force the spatial
pattern of the labelled orbitals. -/
theorem diatomic_pattern (D : SymDiatomic Atom) :
    (∀ μ, D.coeff μ 0 = D.coeff 0 0) ∧ D.coeff 1 1 = -D.coeff 0 1 :=
  pattern_of_bonding_lower D.secular_b D.secular_a D.bridge.2.2 D.ordered D.bonding_lower

/-- The normalization equations of the two labelled orbitals. -/
theorem diatomic_norm (D : SymDiatomic Atom) :
    2 * D.coeff 0 0 * D.coeff 0 0 * (1 + D.s) = 1 ∧
      2 * D.coeff 0 1 * D.coeff 0 1 * (1 - D.s) = 1 :=
  ⟨norm_symmetric (fun μ => D.coeff μ 0) (diatomic_pattern D).1 (D.bridge.2.2 0),
    norm_antisymmetric (fun μ => D.coeff μ 1) rfl (diatomic_pattern D).2 (D.bridge.2.2 1)⟩

/-- **In the symmetric diatomic the left theory's bond order equals the off-diagonal Mulliken
contraction** between the two atoms, for every filling table. -/
theorem diatomic_bondOrder (D : SymDiatomic Atom) :
    (bondOrderOf diatomicLabels D.slots).val =
      psOffDiagonalOf D.coeff (occupations D.slots) (symS D.s) := by
  obtain ⟨hb, ha⟩ := diatomic_norm D
  obtain ⟨p1, p2⟩ := diatomic_pattern D
  obtain ⟨e1, e2, _⟩ := electrons_diatomicLabels D.slots
  have key := psOffDiagonal_symmetric_antisymmetric D.s (D.coeff 0 0) (D.coeff 0 1)
    (occOf (D.slots 0)) (occOf (D.slots 1)) D.coeff (occupations D.slots) p1 rfl p2 rfl rfl hb ha
  unfold bondOrderOf
  change (((LCAO.electrons diatomicLabels D.slots .bonding : ℕ) : ℝ) -
    ((LCAO.electrons diatomicLabels D.slots .antibonding : ℕ) : ℝ)) / 2 = _
  rw [e1, e2]
  exact key.symm

/-- The gross population of each atomic orbital is half the conserved electron number. -/
theorem diatomic_gross (D : SymDiatomic Atom) :
    ∀ μ, Mulliken.grossPopulationBasisOf D.coeff (occupations D.slots) (symS D.s) μ =
      (toMulliken (toLCAO D)).electronNumber / 2 := by
  obtain ⟨hb, ha⟩ := diatomic_norm D
  obtain ⟨p1, p2⟩ := diatomic_pattern D
  intro μ
  rw [grossPopulation_symmetric_antisymmetric D.s _ _ _ _ D.coeff (occupations D.slots) p1 rfl p2 rfl
    rfl hb ha μ]
  change _ = (∑ i, occupations D.slots i) / 2
  rw [Fin.sum_univ_two]

/-- Each of the two atoms carries gross population $N/2$ and net charge $Z_A-N/2$: the Mulliken
atomic populations and charges of the symmetric diatomic do not depend on the bond order. -/
theorem diatomic_atoms (D : SymDiatomic Atom) (i : Fin 2) :
    (toMulliken (toLCAO D)).atomPopulation (D.atomOf i) = (toMulliken (toLCAO D)).electronNumber / 2 ∧
      (toMulliken (toLCAO D)).netCharge (D.atomOf i) =
        D.nuclearCharge (D.atomOf i) - (toMulliken (toLCAO D)).electronNumber / 2 := by
  have hf : (Finset.univ.filter (fun μ => D.atomOf μ = D.atomOf i)) = {i} := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact D.two_atoms.eq_iff
  have hpop : (toMulliken (toLCAO D)).atomPopulation (D.atomOf i) =
      (toMulliken (toLCAO D)).electronNumber / 2 := by
    change Mulliken.atomPopulationOf D.atomOf
      (Mulliken.grossPopulationBasisOf D.coeff (occupations D.slots) (symS D.s)) (D.atomOf i) = _
    unfold Mulliken.atomPopulationOf
    rw [hf, Finset.sum_singleton]
    exact diatomic_gross D i
  exact ⟨hpop, by rw [show (toMulliken (toLCAO D)).netCharge (D.atomOf i) =
      D.nuclearCharge (D.atomOf i) - (toMulliken (toLCAO D)).atomPopulation (D.atomOf i) from rfl, hpop]⟩

/-- The Mulliken overlap population of the symmetric diatomic as a function of the occupations. -/
theorem diatomic_overlapPopulation (D : SymDiatomic Atom) :
    overlapPopulationOf D.coeff (occupations D.slots) (symS D.s) =
      D.s * occOf (D.slots 0) / (1 + D.s) - D.s * occOf (D.slots 1) / (1 - D.s) :=
  overlapPopulation_symmetric_antisymmetric D.s _ _ _ _ D.coeff (occupations D.slots)
    (diatomic_pattern D).1 rfl (diatomic_pattern D).2 rfl rfl (diatomic_norm D).1 (diatomic_norm D).2

end ChemRelation
