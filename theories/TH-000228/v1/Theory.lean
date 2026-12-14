import Proofs

/-!
# CRABI — theory document
-/

set_option linter.defProp false
set_option linter.unusedVariables false

namespace CRABI

/-- Aggregated bundle of proved claims. -/
structure Bundle where
  bright_norm : ∀ N : ℕ, 0 < N → dot (bright N) (bright N) = 1
  bright_orth : ∀ N : ℕ, dot (photon N) (bright N) = 0
  coupling : ∀ (N : ℕ) (ω g : ℝ), 0 < N → (ham N ω g (bright N)).1 = coupling g N
  dressed_eigen : ∀ (N : ℕ) (ω g σ : ℝ), 0 < N → σ ^ 2 = 1 →
    ham N ω g (dressed N σ) = smulS (dressedEnergy ω g N σ) (dressed N σ)
  split : ∀ (ω g : ℝ) (N : ℕ), 0 < N → 0 < g →
    dressedEnergy ω g N 1 - ω - (dressedEnergy ω g N (-1) - ω) = CRABI.splitting g N
  jc : ∀ g : ℝ, splitting g 1 = 2 * g
  dark_el : ∀ (N : ℕ) (ω g : ℝ) (c : Fin N → ℝ), isDark c →
    ham N ω g (CRABI.dark c) = smulS ω (CRABI.dark c) ∧ (ham N ω g (CRABI.dark c)).1 = 0
  dark_orth : ∀ (N : ℕ) (c : Fin N → ℝ), isDark c → dot (dark c) (bright N) = 0
  dark_dim : ∀ N : ℕ, 0 < N → Module.finrank ℝ (LinearMap.ker (sumLM N)) = N - 1

def composed_bundle : Bundle :=
  { bright_norm := fun _ hN => bright_norm hN
    bright_orth := bright_orthogonal
    coupling := fun N ω g hN => bright_coupling N ω g hN
    dressed_eigen := fun N ω g σ hN hσ => dressed_eigen N ω g σ hN hσ
    split := fun ω g N hN hg => splitting_eq ω g N hN hg
    jc := jc_reduction
    dark_el := dark_eigen
    dark_orth := dark_orthogonal
    dark_dim := fun N hN => dark_finrank N hN }

def theory_summary : String :=
  "集体 Tavis–Cummings 模型：亮态 |B⟩ 与 |G,1⟩ 的耦合为 g√N，缀饰态 (|G,1⟩±|B⟩)/√2 " ++
  "是能量 ω_c±g√N 的本征态，劈裂 Ω_N=2g√N，N=1 退化为 Jaynes–Cummings 的 2g；" ++
  "满足 Σc_j=0 的 N−1 维暗态子空间与腔解耦、与亮态正交且能量为 ω_c。 / Collective Tavis–Cummings " ++
  "model: the bright state |B⟩ couples to |G,1⟩ with g√N; the dressed states (|G,1⟩±|B⟩)/√2 are " ++
  "eigenstates with energies ω_c±g√N, giving the splitting Ω_N=2g√N, reducing to the Jaynes–Cummings " ++
  "2g at N=1; the (N−1)-dimensional dark subspace Σc_j=0 is decoupled from the cavity, orthogonal to " ++
  "the bright state, and has energy ω_c."

end CRABI
