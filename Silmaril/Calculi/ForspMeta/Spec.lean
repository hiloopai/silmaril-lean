module

public import Silmaril.Calculi.ForspMeta.Program

/-! # Lift a guest primitive relation to the fixed Forsp interpreter -/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta
open Forsp

variable {S D P W : Type}

abbrev Reply (S D P W : Type) := Action S D P × ListStore S D P W

/-- Split a well-typed invocation into a guest request and an untouched
host stack suffix. Only the primitive and store are passed to the relation. -/
def invocation : Op → List (Val S D P W) →
    Option (P × ListStore S D P W × List (Val S D P W))
  | .word .invoke, .data (.value (.prim p)) :: .data (.store st) :: tail => some (p, st, tail)
  | _, _ => none

def replyStack (a : Reply S D P W) (tail : List (Val S D P W)) : List (Val S D P W) :=
  .data (.action a.1) :: .data (.store a.2) :: tail

/-- Choose one permitted reply per invocation. With no reply the host is
blocked. All other operations, including malformed invocations, use the
ordinary handler on inputs where it never consults the guest. -/
def liftPrim [DecidableEq S] (g : Rules S W) (rel : PrimSpec S D P W) :
    PrimSpec Name (Cell S D P W) Op Unit := fun op st out =>
  match invocation op st.stack with
  | some (p, s, tail) => ∃ a, rel p s a ∧
      (.next, { st with stack := replyStack a tail }) = out
  | none => handler g (fun _ s => (.next, s)) op st = out

/-- The outermost host frame restores the binding of the loop thunk. -/
def returned (r : ListResult S D P W) : ListResult Name (Cell S D P W) Op Unit :=
  .done ⟨(.fn, .closure Program.loop.object bindings) :: bindings, [.data (.result r)], ()⟩

end Silmaril.Calculi.ForspMeta
