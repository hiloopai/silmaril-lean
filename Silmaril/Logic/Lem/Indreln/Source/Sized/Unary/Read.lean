module

public import Silmaril.Logic.Lem.Indreln.Source.Sized.Install
public import Silmaril.Logic.Lem.Indreln.Source.Sized.Unary.Thms
public import Silmaril.Logic.Lem.Numeric.Adapter.Match

/-! # Recognize unary rules from the original syntax in the preceding world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Sized.Unary
open Core
open Elaboration (World Scope Publication Namespace)

def domain? (ns : Namespace) (m : Surface.Relation) : Option (Domain ns m) := do
  let b ← (headers ns [m]).toOption
  let ν ← Numeric.Adapter.witness? b.ranges
  match h : b.args (0 : Fin 1) with
  | [a] =>
    have typed := b.typed (0 : Fin 1)
    return ⟨b.params, b.numeric, b.ranges, a, by rw [h] at typed; exact typed, b.predicates, ⟨ν.val, ν.property⟩⟩
  | _ => none

def row? (m : Surface.Relation) (r : Surface.Rule) : Option {x : Row m // x.source = r} :=
  match r with
  | ⟨label, [(x, none)], ⟨g, .lit (.bool a)⟩, name, [⟨s, .ident ⟨y, []⟩⟩]⟩ =>
    if h : name.val = m.name.val ∧ y.val = x.val ∧ x.val ≠ m.name.val then
      some ⟨⟨label, x, g, a, name, s, y, h.1, h.2.1, h.2.2⟩, rfl⟩
    else none
  | _ => none

variable {D : TypeModel}

/-- This executable supplier only constructs the typed certificate.
The installed quantified implementation is noncomputable. -/
def read? (t : Surface.Target) (w : World) (ht : w.types = D) (s : Scope) (d : Surface.Decl)
    (p : Publication) : Option (Batch (ordinary D) t w s d p) := do
  match h : d.val with
  | .relations ts [m] [clause] =>
    let some u := domain? s.visible m | none
    let some ⟨r, eq⟩ := row? m clause | none
    (family w u r D).check? (s := s) t ht (ts := ts) (by rw [eq]; exact h) p
      (by intro v δ q n qs op; cases op) (admitted w.runtime u r D)
  | _ => none

def supply {t cfg} : Supply (ordinary D) t cfg := fun w _ ht s d p _ => read? t w ht s d p

end Silmaril.Logic.Lem.Indreln.Source.Sized.Unary
