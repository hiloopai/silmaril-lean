module

public import Mathlib.Data.Set.Lattice.Indexed
public import Silmaril.Logic.Hoare.Typed.Thms

/-! # Semantics indexed by initial states or owned resources -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Typed

universe u v w a b

/-- Use this adapter when all predicates on initial states are
available. A state can include logical parameters or an owned part.
The model decides which frames and executions must be checked there. -/
structure Pointwise (P : Program.{u, v, w}) where
  State : P.Input → Type a
  Post : P.Input → P.Output → Type b
  [postOrder : ∀ i o, Preorder (Post i o)]
  valid : ∀ {i o}, P.Code i o → Post i o → State i → Prop
  ends : ∀ {i o}, P.Code i o → State i → Prop

attribute [instance] Pointwise.postOrder

variable {P : Program.{u, v, w}} (M : Pointwise.{u, v, w, a, b} P)

@[implicit_reducible] def Pointwise.logic : HoareLogic P where
  Pre i := Set (M.State i)
  Post := M.Post
  partialValid p c q := ∀ s ∈ p, M.valid c q s
  must p c := ∀ s ∈ p, M.ends c s

@[reducible] instance : HasHoareLogic P M := ⟨M.logic⟩

instance : WLP M.logic where
  wlp c q := {s | M.valid c q s}
  spec _ _ _ := Iff.rfl

instance : WP M.logic where
  wp c q := {s | M.valid c q s ∧ M.ends c s}
  spec _ _ _ := ⟨fun h s hs => ⟨h.1 s hs, h.2 s hs⟩,
    fun h => ⟨fun _ hs => (h hs).1, fun _ hs => (h hs).2⟩⟩

end Silmaril.Logic.Hoare.Typed
