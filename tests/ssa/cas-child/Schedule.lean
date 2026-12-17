module

import Silmaril.SSA.CASChild.Thms

namespace SSA
open Nom RAV CASChoice CASWinners

-- Either contender can win in a live child slot. The continuation
-- may retain a name; require the whole schedule to avoid it.
example (σ : CASChild.Pool ℕ (Val ℕ)) (vs : Views ℕ) (m : Mem ℕ) (tid address : ℕ)
    (K : Val ℕ → Flip.Program ℕ (Val ℕ))
    (hk : ∀ π : FinPerm ℕ, π address = address → ∀ x, π • K x = K (π • x))
    (tree : σ.tree (.inl tid) = some (Tree.bind (Flip.program id) K)) (winner : Bit) :
    ∃ B w, address ∉ B ∧ CASContinuation.ViewsEq B w vs ∧
      Machine.Chain (fun (c : CASChild.Cfg ℕ (Val ℕ) × Mem ℕ) N d =>
        RPoolStep (Atomic.mach ℕ) c.1 c.2 N d.1 d.2)
        ((σ, vs), m) B ((σ.setTree (.inl tid) (K (toNum winner)), w), m) := by
  obtain ⟨B, w, fr, rest⟩ := CASChild.replay (v := vs) (m := m) (D := {address})
    (fun _ _ => rfl) (fun π f => hk π (f address (Finset.mem_singleton_self _))) tree winner {address}
  exact ⟨B, w, Finset.disjoint_singleton_right.mp fr, rest⟩

end SSA
