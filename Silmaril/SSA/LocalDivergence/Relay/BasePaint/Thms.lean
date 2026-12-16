module

public import Silmaril.SSA.LocalDivergence.Relay.Painted.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Turns.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.BasePaint

/-!
# Register actions under credential replacement

Replacement preserves the register both in the actor's part and in the
product of the remaining slots. The same machine outcome can be used
with a different continuation in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool

variable {X : Type} {σ σ' τ : Config X} {g p : PartR} {t y : ℤ} {c : Credit}
  {B N D : Finset ℤ}

/-- When the pool and environment are supported by the known names, the only
additional names learned at any step are those made by the step. -/
theorem step_known [Nominal ℤ X] (hs : Step engine sem σ g t B N σ')
    (hσ : Supports (↑D : Set ℤ) σ) (hg : supp g ⊆ D) : D ∪ N = D ∪ B :=
  Proofs.BasePaint.step_known hs hσ hg

namespace Painted

/-- A machine instruction can use the same result, fresh names and learned names
with either continuation. -/
theorem step_base {k : Op} {v : k.arg} {κ κ' : k.ret → Code X}
    (h : Painted y c σ τ) (hg : paint y c g = g) (hs : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hu : τ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ', paint y c p)) :
    ∃ (b : k.ret) (w : World), σ' = σ.setThr t (κ b) (w, p.2) ∧
      Step engine sem τ g t B N (τ.setThr t (κ' b) (paint y c (w, p.2))) :=
  Proofs.BasePaint.step_base h hg hs ht hu

theorem step_read {f f' : Msg → Code X} {m : Msg}
    (h : Painted y c σ τ) (hg : paint y c g = g) (hs : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (readMsg f, p)) (hw : p.1 = some ⟨m⟩)
    (hu : τ.pool.val t = some (readMsg f', paint y c p)) :
    Step engine sem τ g t B N (τ.setThr t (f' m) (paint y c p)) := by
  obtain ⟨_, _, _, hs'⟩ := h.step_base hg hs ht hu
  rw [(read_inv hs' hu hw).2.2] at hs'
  exact hs'

theorem step_write {m : Msg} {k k' : Code X}
    (h : Painted y c σ τ) (hg : paint y c g = g) (hs : Step engine sem σ g t B N σ')
    (ht : σ.pool.val t = some (writeMsg m k, p)) (hw : p.1 ≠ none)
    (hu : τ.pool.val t = some (writeMsg m k', paint y c p)) :
    Step engine sem τ g t B N (τ.setThr t k' (paint y c (some ⟨m⟩, p.2))) := by
  obtain ⟨_, _, _, hs'⟩ := h.step_base hg hs ht hu
  rw [(write_inv hs' hu hw).2.2] at hs'
  exact hs'

end Painted
end SSA.LocalDivergence.Relay
