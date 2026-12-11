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
    if sel : Elaboration.selected t ts ∧ p = publication [m] ∧ p.valid s then
      if fits : Numeric.Adapter.agreesWithSpec s m.name.val ⟨u.params, u.ranges, .arr u.arg .bool⟩ ∧
          w.lookup (s.key m.name.val) = none ∧ w.familyAt (s.key m.name.val) = none then
        return {
          types := ht, targets := ts, ms := [m], rs := [r.source], original := by rw [eq]; exact h
          selected := sel.1, published := sel.2.1, valid := sel.2.2
          family := family w u r D
          fits := fun i => by cases Fin.eq_zero i; exact fits.1
          fresh := fun i => by cases Fin.eq_zero i; exact fits.2
          realizes := by intro v δ q n qs op; cases op
          mono := admitted w.runtime u r D }
      else none
    else none
  | _ => none

def supply {t cfg} : Supply (ordinary D) t cfg := fun w _ ht s d p _ => read? t w ht s d p

end Silmaril.Logic.Lem.Indreln.Source.Sized.Unary
