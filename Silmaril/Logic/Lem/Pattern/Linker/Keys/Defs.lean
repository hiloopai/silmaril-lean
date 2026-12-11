module

public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Constructor

/-! # Source keys for the new binders in a Lem pattern arm -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Keys

open Core (Ty Ctx)
open Elaboration

variable {n : Nat}

def element : Option (Ty n) → Option (Ty n)
  | some (.list a) => some a
  | _ => none

/-- A path through one original pattern. Tuple positions count source
components. The tail of a cons has the grouping of the entire list. -/
inductive Projects (w : World) (ns : Namespace) (ps : List String) :
    Surface.Pattern → Option (Ty ps.length) → String → Ty ps.length → Prop where
  | name {s x k} : Projects w ns ps ⟨s, .app ⟨x, []⟩ []⟩ (some k) x.val k
  | argument {s path q qs a ts x k} (i : Fin (q :: qs).length) :
      ts.length = (q :: qs).length → Domains w ns path a ts →
      Projects w ns ps ((q :: qs).get i) ts[i.val]? x k →
      Projects w ns ps ⟨s, .app path (q :: qs)⟩ (some a) x k
  | alias {s p x k} : Projects w ns ps ⟨s, .alias p x⟩ (some k) x.val k
  | inner {s p x g y k} : Projects w ns ps p g y k → Projects w ns ps ⟨s, .alias p x⟩ g y k
  | paren {s p g y k} : Projects w ns ps p g y k → Projects w ns ps ⟨s, .paren p⟩ g y k
  | typed {s p t g y k} : Projects w ns ps p g y k → Projects w ns ps ⟨s, .typed p t⟩ g y k
  | written {s p t u y k} : Shape.TypeOf ns ps t.val u →
      Projects w ns ps p (some u) y k → Projects w ns ps ⟨s, .typed p t⟩ none y k
  | tuple {s qs g y k} (i : Fin qs.length) :
      (∀ xs ∈ g.bind Shape.parts, xs.length = qs.length) →
      Projects w ns ps (qs.get i) ((g.bind Shape.parts).bind (·[i.val]?)) y k →
      Projects w ns ps ⟨s, .tuple qs⟩ g y k
  | item {s qs g y k} (i : Fin qs.length) :
      Projects w ns ps (qs.get i) (element g) y k → Projects w ns ps ⟨s, .list qs⟩ g y k
  | head {s p q g y k} : Projects w ns ps p (element g) y k → Projects w ns ps ⟨s, .cons p q⟩ g y k
  | tail {s p q g y k} : Projects w ns ps q g y k → Projects w ns ps ⟨s, .cons p q⟩ g y k

variable {w : World} {ns : Namespace} {ps : List String} {p : Surface.Pattern} {g : Option (Ty ps.length)}

abbrev Hints (w : World) (ns : Namespace) (ps : List String) (p : Surface.Pattern) (g : Option (Ty ps.length)) :=
  (x : String) → Option {k // Projects w ns ps p g x k}

def Hints.lift {q h} (ks : Hints w ns ps p g)
    (up : ∀ {x k}, Projects w ns ps p g x k → Projects w ns ps q h x k) : Hints w ns ps q h :=
  fun x => (ks x).map fun k => ⟨k.val, up k.property⟩

/-- Extract grouping before lowering erases it. Each returned key has a
source path. Unknown grouping supplies no key for a whole value. -/
def read (w : World) (ns : Namespace) (ps : List String) (isBinder : Surface.Name → Bool) :
    Nat → (p : Surface.Pattern) → (g : Option (Ty ps.length)) → Check (Hints w ns ps p g)
  | 0, p, _ => reject p.span "pattern key depth exhausted"
  | fuel+1, ⟨s, node⟩, g =>
    let go := read w ns ps isBinder fuel
    match node, g with
    | .app ⟨x, []⟩ [], some k =>
      return fun y => if h : x.val = y ∧ isBinder x then some ⟨k, h.1 ▸ .name⟩ else none
    | .app path (q :: qs), some k => do
      if TupleShape.clear (TupleShape.lower k) then return fun _ => none
      let some ts := domains w ns path k (q :: qs).length
        | reject s "unknown source grouping for constructor arguments"
      let ks ← gather fun i : Fin (q :: qs).length => go ((q :: qs).get i) ts.val[i.val]?
      return fun x => (List.finRange (q :: qs).length).findSome? fun i =>
        (ks i).lift (.argument i ts.property.1 ts.property.2) x
    | .alias p x, some k => do
      let sub ← go p (some k)
      return fun y => if h : x.val = y then some ⟨k, h ▸ .alias⟩ else sub.lift .inner y
    | .alias p _, none => return (← go p none).lift .inner
    | .paren p, g => return (← go p g).lift .paren
    | .typed p ty, some k => do
      if let some written := Shape.typeKeys ns ps (ty.span.stop.offset + 1) ty then
        if written.val ≠ k then reject s "conflicting tuple grouping on pattern annotation"
      return (← go p (some k)).lift .typed
    | .typed p ty, none => do
      match Shape.typeKeys ns ps (ty.span.stop.offset + 1) ty with
      | none => return (← go p none).lift .typed
      | some w => return (← go p (some w.val)).lift (.written w.property)
    | .tuple qs, g => do
      let parts := g.bind Shape.parts
      if ok : ∀ xs ∈ parts, xs.length = qs.length then
        let ks ← gather fun i : Fin qs.length => go (qs.get i) (parts.bind (·[i.val]?))
        return fun x => (List.finRange qs.length).findSome? fun i => (ks i).lift (.tuple i ok) x
      else reject s "conflicting tuple grouping on pattern input"
    | .list qs, g => do
      let ks ← gather fun i : Fin qs.length => go (qs.get i) (element g)
      return fun x => (List.finRange qs.length).findSome? fun i => (ks i).lift (.item i) x
    | .cons p q, g => do
      let h ← go p (element g)
      let t ← go q g
      return fun x => t.lift .tail x <|> h.lift .head x
    | _, _ => return fun _ => none

variable {ls : List String} {Γ : Ctx ps.length ls.length}

/-- Only new slots receive projected keys. Check the actual carrier of
each slot and reuse the linker's suffix and shadowing discipline. -/
def Hints.at (ks : Hints w ns ps p g) (x : String) (a : Ty ps.length) :
    Option {k : TupleShape.Key a // Projects w ns ps p g x k.val} := do
  let v ← ks x
  Shape.pack a v.val v.property

def Hints.extend (ks : Hints w ns ps p g) (δ : Shape.Locals Γ)
    (xs : List String) (ctx : Ctx ps.length xs.length) : Shape.Locals ctx := fun i =>
  if i.val < xs.length - ls.length then (ks.at (xs.get i) (ctx i)).map Subtype.val
  else δ.forward (ls := ls) xs ctx i

end Silmaril.Logic.Lem.Pattern.Linker.Keys
