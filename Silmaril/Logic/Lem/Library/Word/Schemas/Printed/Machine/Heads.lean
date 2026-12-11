module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Read
import Silmaril.Proofs.Logic.Lem.Library.Word.Schemas.Printed.Machine.References

/-! # Recovering the qualified relation and negation heads -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
open Core Elaboration CrossTarget Observations
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
  (c : Linked.Certificate d) {a : Ty 0}

def relational? (a : Ty 0) : (s : Scheme) → (p : Symbol d s) →
    Option {r : Rel d a // HEq p (Symbol.rel r)}
  | _, .rel (a := b) r => if e : b = a then some ⟨e ▸ r, by cases e; rfl⟩ else none
  | _, _ => none

theorem global_eq (f : Closed (F d) a) (r : Ref (F d) 0) (e : f.erase = .global r)
    (x : Symbol d ⟨0, a⟩) (h : r.scheme = ⟨0, a⟩) (k : HEq r.sym x) : f = embed d x :=
  Proofs.global_eq d f r e x h k

def relation? (f : Closed (F d) (Basic.cmpTy a)) :
    Option {r : Rel d a // f = embed d (.rel r)} := do
  match e : f.erase with
  | .global r =>
    if h : r.scheme = ⟨0, Basic.cmpTy a⟩ then
      let ⟨x, y⟩ ← relational? d a _ r.sym
      return ⟨x, global_eq d f r e _ h y⟩
    else none
  | _ => none

def negative? : (s : Scheme) → (p : Symbol d s) → Option (PLift (HEq p (Symbol.neg (d := d))))
  | _, .neg => some ⟨.rfl⟩
  | _, _ => none

def neg? (f : Closed (F d) (.arr .bool .bool)) : Option (PLift (f = embed d .neg)) := do
  match e : f.erase with
  | .global r =>
    if h : r.scheme = ⟨0, .arr .bool .bool⟩ then
      let ⟨y⟩ ← negative? d _ r.sym
      return ⟨global_eq d f r e _ h y⟩
    else none
  | _ => none
end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
