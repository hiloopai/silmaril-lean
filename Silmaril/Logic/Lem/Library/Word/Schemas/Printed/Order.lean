module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Thms
public import Mathlib.Data.List.Forall2

/-! # Scheduling the two native word libraries by selected source keys -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Order
open Elaboration CrossTarget
open Standard.VerifiedTargets.Emitted (Fields)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)

def key? (owner : String) (q : Obligation (world d)) : Option String :=
  match q.kind, q.key with
  | .assertion, [name, k] => if name == owner then some k else none
  | _, _ => none

def keys (owner : String) := d.development.obligations.filterMap (key? d owner)

def scan {R : String → Fields → Prop} (owner : String)
    (verify : ∀ k xs, Except String (PLift (R k xs))) :
    (names : List String) → (rows : List Fields) → Except String (PLift (List.Forall₂ R names rows))
  | [], [] => .ok ⟨.nil⟩
  | [], _ :: _ => .error s!"unexpected trailing {owner} assertion"
  | k :: _, [] => .error s!"missing {owner}.{k}"
  | k :: names, xs :: rows => do
    let q ← verify k xs
    let tail ← scan owner verify names rows
    return ⟨.cons q.down tail.down⟩

def Ordered (owner : String) (R : String → Fields → Prop) (rows : List Fields) : Prop :=
  (d.development.obligations.map (·.key)).Nodup ∧ List.Forall₂ R (keys d owner) rows

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Order
