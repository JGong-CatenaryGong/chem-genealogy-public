import Proofs

/-!
# Mark–Houwink equation (TH-000047): concrete checks of the supporting lemmas

Numerical spot checks of the lemmas and witness worlds of `Proofs.lean`. They
are not used by `Theory.lean`; the non-emptiness and essentiality checks of the
main theorems live in `Theory.lean` itself.
-/

namespace MarkHouwink.Proofs.Checks

/-- `rpow_mul_inv` at $M_v = 9$, $a = 2$: $81^{1/2} = 9$. -/
example : ((9 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = 9 := rpow_mul_inv (by norm_num) (by norm_num)

/-- `rpow_inj_of_ne_one` at base $2$: the exponent is determined. -/
example (α α' : ℝ) (h : (2 : ℝ) ^ α = (2 : ℝ) ^ α') : α = α' :=
  rpow_inj_of_ne_one (by norm_num) (by norm_num) h

/-- `log_mul_rpow` and `exp_log_add_rpow` at $K = 3$, $M_v = 4$, $a = 2$. -/
example :
    Real.log 48 = Real.log 3 + 2 * Real.log 4 ∧
      Real.exp (Real.log 3 + 2 * Real.log 4) = 48 := by
  have h48 : (48 : ℝ) = 3 * (4 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h48, log_mul_rpow (by norm_num) (by norm_num) 2, ← exp_log_add_rpow (by norm_num)
    (by norm_num) 2]
  exact ⟨rfl, rfl⟩

/-- `one_lt_rpow_iff`, `rpow_lt_one_iff` and `rpow_eq_one_iff` at base $2$ with
exponents $3$, $-3$, $0$. -/
example :
    (1 < (2 : ℝ) ^ (3 : ℝ) ↔ 0 < (3 : ℝ))
    ∧ ((2 : ℝ) ^ (-(3 : ℝ)) < 1 ↔ -(3 : ℝ) < 0)
    ∧ ((2 : ℝ) ^ (0 : ℝ) = 1 ↔ (0 : ℝ) = 0) :=
  ⟨one_lt_rpow_iff (by norm_num) 3, rpow_lt_one_iff (by norm_num) (-(3 : ℝ)),
   rpow_eq_one_iff (by norm_num) 0⟩

/-- The ideal world with $K = 3$, $a = 2$: the equation holds, $[\eta] = 48$ at
$M_v = 4$, and only the pair $(3,2)$ satisfies the equation. -/
example : holds (ideal (fun _ => 3) (fun _ => 2) (fun _ => by norm_num)) ⟨0, 0, 0⟩
    ∧ (ideal (fun _ => 3) (fun _ => 2) (fun _ => by norm_num)).eta ⟨0, 0, 0⟩
        (sample 4 (by norm_num)) = 48
    ∧ ∀ k α : ℝ,
        holdsWith (ideal (fun _ => 3) (fun _ => 2) (fun _ => by norm_num)).eta ⟨0, 0, 0⟩ k α →
        k = 3 ∧ α = 2 := by
  refine ⟨ideal_holds _ _ _ _, ?_, ?_⟩
  · rw [ideal_eta, sample_Mv]
    norm_num
  · intro k α h
    have hu := holdsWith_unique _ _ 3 2 k α (fun _ => rfl) h (by norm_num)
    exact ⟨hu.1.symm, hu.2.symm⟩

/-- The shifted world takes the values $2, 3, 4, 7$ at $M_v = 1, 2, 3, 6$, and
no constants satisfy the equation there; in particular not $(K,a) = (2,1)$. -/
example : shifted.eta (⟨0, 0, 0⟩ : System) (sample 1 Real.zero_lt_one) = 2
    ∧ shifted.eta ⟨0, 0, 0⟩ (sample 2 (by norm_num)) = 3
    ∧ shifted.eta ⟨0, 0, 0⟩ (sample 3 (by norm_num)) = 4
    ∧ shifted.eta ⟨0, 0, 0⟩ (sample 6 (by norm_num)) = 7
    ∧ ¬ holdsWith shifted.eta ⟨0, 0, 0⟩ 2 1 :=
  ⟨(shifted_values _).1, (shifted_values _).2.1, (shifted_values _).2.2.1,
   (shifted_values _).2.2.2, not_holdsWith_shifted _ _ _⟩

/-- The zero measurement satisfies the equation with $k = 0$ and every exponent. -/
example (α : ℝ) (s : System) : holdsWith (fun _ _ => (0 : ℝ)) s 0 α :=
  holdsWith_zero _ (fun _ _ => rfl) s α

end MarkHouwink.Proofs.Checks
