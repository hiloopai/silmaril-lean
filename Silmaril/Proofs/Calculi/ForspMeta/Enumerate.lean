module

public import Silmaril.Calculi.ForspMeta.Enumerate
import Silmaril.Proofs.Calculi.ForspMeta.Relation
import Silmaril.Proofs.Calculi.ForspMeta.Execution

public section
namespace Silmaril.Calculi.ForspMeta.Proofs
open Forsp

variable {S D P W : Type} [DecidableEq S] (g : Rules S W) (h : Replies S D P W)

private theorem memCollect (n : Nat) (t out : ListResult Name (Cell S D P W) Op Unit) :
    out ∈ collect g h (interact rules n t) ↔ continues rules (liftPrim g (offered h)) n t out := by
  induction n generalizing t with
  | zero => cases t <;> simp [interact, collect, continues, within_zero, eq_comm]
  | succ n ih =>
    cases t with
    | done | error => simp [interact, collect, continues, eq_comm]
    | more c =>
      rw [interact, continues, unfoldWithin]
      cases dispatch rules c with
      | inl u => exact ih u
      | inr req =>
        obtain ⟨op, rest⟩ := req
        simp only [collect, liftPrim]
        cases invocation op c.store.stack with
        | none => simp only [exists_eq_left', ih]
        | some req =>
          obtain ⟨p, s, tail⟩ := req
          simp only [List.mem_flatMap, ih, offered]
          grind

theorem memInterpretAll (n : Nat) (c : ListConfig S D P W) (r : ListResult S D P W) :
    r ∈ interpretAll g h n c ↔ Within g (offered h) n c r := by
  rw [interpretAll, List.mem_filterMap]
  simp only [memCollect, continues, hostIff _ _ _ _ _ (Nat.le_refl _)]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, he⟩
    cases Option.some.inj he
    exact ht
  · intro hr
    exact ⟨returned r, ⟨r, hr, rfl⟩, rfl⟩

end Silmaril.Calculi.ForspMeta.Proofs
