import Proofs

/-!
# Statement bundle for the deficiency-zero formalization

`Result` collects the two proved halves of the card statement:

* the deficiency arithmetic `δ = 0 ↔ m ≤ ℓ + s` (and positive deficiency iff
  `ℓ + s < m`);
* complex balance ⇒ stationarity of the mass-action flux, via the discrete
  divergence identity `∑_c w_c (in_c - out_c) = ∑_r (w_{t(r)} - w_{s(r)}) v_r`.
-/

namespace D0T

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Main result bundle.**

1. `δ = 0` iff the complexes are covered by linkage classes plus rank.
2. `δ > 0` iff `ℓ + s < m`.
3. A complex-balanced concentration vector makes every weighted total flux
   vanish, i.e. it is a stationary point of the mass-action ODE.
4. The weighted flux is not identically zero: a single reaction `A → B` with
   weight `(0,1)` and unit concentrations has flux equal to its rate `k`. -/
theorem Result :
    (∀ N : NetworkData, deficiency N = 0 ↔ N.m ≤ N.ell + N.s) ∧
    (∀ N : NetworkData, 0 < deficiency N ↔ N.ell + N.s < N.m) ∧
    (∀ (N : ComplexNetwork ι) (w : ι → ℝ) (x : ι → ℝ),
        ComplexBalanced N x → weightedFlux N w x = 0) ∧
    (∀ k : ℝ,
        weightedFlux
          ({ reactions := {(0, 1)}
             rateLaw := fun _ => firstOrderRateLaw k } : ComplexNetwork (Fin 2))
          (fun i => (i : ℝ)) (fun _ => 1) = k) :=
  ⟨deficiency_eq_zero_iff, deficiency_pos_iff,
    fun N w x h => complex_balanced_stationary N w x h,
    fun k => single_reaction_flux_eq k⟩

/-- The two-complex reversible network `A ⇌ B` with `kf = 2`, `kb = 3` is
complex balanced at `x = (3, 2)`, and its weighted flux vanishes there. -/
theorem twoState_witness :
    weightedFlux (twoStateNetwork 2 3) (fun i => (i : ℝ))
      (fun i => if i = (0 : Fin 2) then 3 else 2) = 0 := by
  unfold weightedFlux twoStateNetwork flowRate firstOrderRateLaw
  simp
  norm_num

end D0T
