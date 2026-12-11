module

public import Silmaril.Calculi.ForspMeta.Spec
public import Silmaril.Calculi.Forsp.Interaction

/-! # Execute the fixed interpreter with finitely many replies per request -/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta
open Forsp

variable {S D P W : Type}

abbrev Replies (S D P W : Type) := P → ListStore S D P W → List (Reply S D P W)

def offered (h : Replies S D P W) : PrimSpec S D P W := fun p st a => a ∈ h p st

variable [DecidableEq S] (g : Rules S W) (h : Replies S D P W)

/-- Follow the core's host request tree. Only guest invocations fork. -/
def collect : Interaction Name (Cell S D P W) Op (Env Name (Cell S D P W) Op)
    (List (Val S D P W)) Unit → List (ListResult Name (Cell S D P W) Op Unit)
  | .stop r => [r]
  | .ask op st k =>
    match invocation op st.stack with
    | none => collect (k (handler g (fun _ s => (.next, s)) op st))
    | some (p, s, tail) => (h p s).flatMap fun a =>
        collect (k (.next, { st with stack := replyStack a tail }))

/-- Empty reply lists prune paths. Distinct paths may report the same result. -/
def interpretAll (n : Nat) (c : ListConfig S D P W) : List (ListResult S D P W) :=
  (collect g h (interact rules (budget n) (.more (start n c)))).filterMap decode

end Silmaril.Calculi.ForspMeta
