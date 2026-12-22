import Proofs.QuadraticForm

open Matrix SimpleGraph

namespace FIEDLER

section KernelLemmas

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

/-- Membership in `kernelL G` is `L *ᵥ x = 0`. -/
lemma mem_kernelL {x : V → ℝ} : x ∈ kernelL G ↔ laplacian G *ᵥ x = 0 := by
  simp [kernelL, LinearMap.mem_ker, Matrix.toLin'_apply]

/-- The all-ones vector belongs to `ker L` for every graph (even on the empty vertex type). -/
lemma onesVector_mem_kernelL : onesVector V ∈ kernelL G := by
  rw [mem_kernelL]
  exact laplacian_mulVec_onesVector G

omit [Fintype V] [DecidableEq V] in
/-- The all-ones vector is nonzero when there is at least one vertex. -/
lemma onesVector_ne_zero [Nonempty V] : onesVector V ≠ 0 := by
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := congrFun h v
  simp [onesVector] at hv

/-- `x ∈ ker L` iff `x` is equal on adjacent vertices. -/
lemma mem_kernelL_iff_forall_adj {x : V → ℝ} :
    x ∈ kernelL G ↔ ∀ i j : V, G.Adj i j → x i = x j := by
  rw [mem_kernelL, laplacian_eq_lapMatrix]
  exact G.lapMatrix_mulVec_eq_zero_iff_forall_adj

/-- `x ∈ ker L` iff `x` is equal on any reachable pair of vertices. -/
lemma mem_kernelL_iff_forall_reachable {x : V → ℝ} :
    x ∈ kernelL G ↔ ∀ i j : V, G.Reachable i j → x i = x j := by
  rw [mem_kernelL, laplacian_eq_lapMatrix]
  exact G.lapMatrix_mulVec_eq_zero_iff_forall_reachable

/-- `x ∈ ker L` iff `x` takes equal values at vertices with the same connected component. -/
lemma mem_kernelL_iff_componentMk_eq {x : V → ℝ} :
    x ∈ kernelL G ↔ ∀ i j : V, G.connectedComponentMk i = G.connectedComponentMk j → x i = x j := by
  rw [mem_kernelL_iff_forall_reachable]
  exact ⟨fun h i j hm => h i j (ConnectedComponent.exact hm),
    fun h i j r => h i j (ConnectedComponent.sound r)⟩

/-- `x ∈ ker L` iff `x` is constant on each connected component (`IsComponentConstant`). -/
lemma mem_kernelL_iff_componentConstant {x : V → ℝ} :
    x ∈ kernelL G ↔ IsComponentConstant G x := by
  rw [mem_kernelL_iff_forall_reachable]
  constructor
  · intro h
    exact ⟨Quot.lift x (fun a b hab => h a b hab), fun v => rfl⟩
  · rintro ⟨c, hc⟩ i j hij
    rw [hc i, hc j, ConnectedComponent.sound hij]

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq V] in
/-- Component-constancy in the pointwise value-per-component form: on each component `c`
there exists a real value `r` such that `x v = r` for all vertices `v` of component `c`. -/
lemma isComponentConstant_iff_forall_component {x : V → ℝ} :
    IsComponentConstant G x ↔
      ∀ c : G.ConnectedComponent, ∃ r : ℝ, ∀ v : V, G.connectedComponentMk v = c → x v = r := by
  constructor
  · rintro ⟨c, hc⟩ comp
    exact ⟨c comp, fun v hv => by rw [hc v, hv]⟩
  · intro h
    have hex : ∀ c : G.ConnectedComponent, ∃ r : ℝ, ∀ v : V, G.connectedComponentMk v = c → x v = r :=
      h
    choose f hf using hex
    exact ⟨f, fun v => hf (G.connectedComponentMk v) v rfl⟩

/-- `x` constant on each connected component is equivalent to `x` being constant along
reachable vertex pairs. -/
lemma isComponentConstant_iff_reachable {x : V → ℝ} :
    IsComponentConstant G x ↔ ∀ i j : V, G.Reachable i j → x i = x j := by
  rw [← mem_kernelL_iff_componentConstant, mem_kernelL_iff_forall_reachable]

/-- **Nullity equals number of connected components**: `dim ker L = card G.ConnectedComponent`. -/
lemma finrank_kernel_eq_card_components :
    Module.finrank ℝ (kernelL G) = Fintype.card G.ConnectedComponent :=
  G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix.symm

/-- Same component-count identity with `Nat.card`. -/
lemma finrank_kernel_eq_natCard_components :
    Module.finrank ℝ (kernelL G) = Nat.card G.ConnectedComponent := by
  rw [finrank_kernel_eq_card_components, Nat.card_eq_fintype_card]

end KernelLemmas

end FIEDLER
