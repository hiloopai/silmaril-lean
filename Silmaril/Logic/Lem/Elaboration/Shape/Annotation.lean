module

public import Silmaril.Logic.Lem.Elaboration.Signature.Defs
public import Silmaril.Logic.Lem.TupleShape.Thms

/-! # Keys from the original grouping of Lem type annotations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ty)
open Datatype.Source (Arg)

/-- Keep the ordinary arguments in source order. Lengths are specialized
separately, using the same checked profile as the ordinary type rule. -/
def slots (ts : List Surface.Ty) : List Surface.Ty :=
  ts.filter fun t => (sizeArg t.val).isNone

def sizes {ps} (e : Datatype.Source.Entry) (args : List (Arg (rigidProfile ps))) (ok : Arg.Fits args e.params)
    (i : Fin e.params.lengths.length) :=
  ((Arg.lengths args).get (i.cast ok.lengths.symm)).eval Fin.elim0

def template {ps} (e : Datatype.Source.Entry) (args : List (Arg (rigidProfile ps))) (ok : Arg.Fits args e.params) :=
  e.body.erase (sizes e args ok)

def actual {ps} (e : Datatype.Source.Entry) (args : List (Arg (rigidProfile ps))) (ok : Arg.Fits args e.params)
    (i : Fin e.params.types.length) : Ty ps.length :=
  ((Arg.types args).get (i.cast ok.types.symm)).erase Fin.elim0

/-- Only bool and list remain reserved. A visible nat can have a profile. -/
def tableType (p : Surface.Path) (ts : List Surface.Ty) : Bool :=
  match ts with
  | [] => components p != ["bool"]
  | [_] => components p != ["list"]
  | _ => true

/-- At an unambiguous component the key is forced by the carrier.
The leaf premise distinguishes complete type formation from reading
boundaries in a separately checked instance. -/
inductive TypeLayout (ns : Namespace) (ps : List String) (leaf : Surface.TypeNode → Ty ps.length → Prop) :
    Surface.TypeNode → Ty ps.length → Prop where
  | clear {t a} : leaf t a → TupleShape.clear a → TypeLayout ns ps leaf t a
  | paren {t a} : TypeLayout ns ps leaf t.val a → TypeLayout ns ps leaf (.paren t) a
  | arrow {t u a b} : TypeLayout ns ps leaf t.val a → TypeLayout ns ps leaf u.val b → TypeLayout ns ps leaf (.arrow t u) (.arr a b)
  | list {p t a} : components p = ["list"] → TypeLayout ns ps leaf t.val a → TypeLayout ns ps leaf (.app p [t]) (.list a)
  | named {p ts c sizes ks} : tableType p ts → ns.typeBindingAt (components p) = none →
      ns.typeAt (components p) = some c → c.name ≠ "#tuple" → c.numArity = 0 →
      (width : c.arity = ts.length) → (∀ i, TypeLayout ns ps leaf (ts.get (i.cast width)).val (ks i)) →
      TypeLayout ns ps leaf (.app p ts) (.named c sizes ks)
  | binding {p ts e args k} (ok : Arg.Fits args e.params) (ks : Fin e.params.types.length → Ty ps.length) :
      tableType p ts → ns.typeBindingAt (components p) = some e → TypeArgs ns ps ts args →
      e.HasKey k → (width : e.params.types.length = (slots ts).length) →
      (∀ i, TypeLayout ns ps leaf ((slots ts).get (i.cast width)).val (ks i)) →
      (∀ i, TupleShape.lower (ks i) = actual e args ok i) →
      TypeLayout ns ps leaf (.app p ts) ((k.val.erase (sizes e args ok)).subst ks)
  | tuple {ts : List Surface.Ty} (ks : Fin ts.length → Ty ps.length) :
      2 ≤ ts.length → (∀ i, TypeLayout ns ps leaf (ts.get i).val (ks i)) →
      TypeLayout ns ps leaf (.tuple ts) (TupleShape.tuple (List.ofFn ks))

/-- Grouping and formation of a complete type. -/
abbrev TypeOf (ns : Namespace) (ps : List String) := TypeLayout ns ps (TypeIn ns ps)

/-- Grouping alone. Partial annotations also require a checked instance
of the complete numbered template. An ambiguous wildcard has no rule. -/
abbrev Boundaries (ns : Namespace) (ps : List String) := TypeLayout ns ps (fun _ a => TupleShape.Ordinary a)

/-- Check a proposed key against its actual carrier before any use. -/
def pack {n} {R : Ty n → Prop} (a : Ty n) (k : Ty n) (h : R k) :
    Option {x : TupleShape.Key a // R x.val} :=
  if ok : TupleShape.Valid k ∧ TupleShape.lower k = a then some ⟨⟨k, ok⟩, h⟩ else none

def clearType (ns : Namespace) (ps : List String) (fuel : Nat) (t : Surface.Ty) :
    Option {a // TypeOf ns ps t.val a} := do
  let ⟨a, h⟩ ← (lowerTypeIn ns ps fuel t).toOption
  if hc : TupleShape.clear a then return ⟨a, .clear h hc⟩ else none

/-- Freeze the declaration's tuple boundaries before specializing lengths
and substituting original keys. Only the arguments use the current scope. -/
def tableKeys (ns : Namespace) (ps : List String) (fuel : Nat)
    (go : (t : Surface.Ty) → Option {a // TypeOf ns ps t.val a}) (p : Surface.Path) (ts : List Surface.Ty) :
    Option {a // TypeOf ns ps (.app p ts) a} :=
  if ht : tableType p ts then
    let get := fun t => (go t).elim (reject t.span "unknown type argument grouping") Except.ok
    match hb : ns.typeBindingAt (components p) with
    | none =>
      match hn : ns.typeAt (components p) with
      | none => none
      | some c =>
        if h : c.name ≠ "#tuple" ∧ c.numArity = 0 ∧ c.arity = ts.length then do
          let xs ← (gather fun i : Fin c.arity => get (ts.get (i.cast h.2.2))).toOption
          let sizes := fun i : Fin c.numArity => (i.cast h.2.1).elim0 (α := Nat)
          return ⟨.named c sizes (fun i => (xs i).val),
            .named ht hb hn h.1 h.2.1 h.2.2 (fun i => (xs i).property)⟩
        else none
    | some e => do
      let ⟨args, hs⟩ ← (typeArguments ns ps (lowerTypeIn ns ps fuel) ts).toOption
      if ok : Arg.Fits args e.params then
        if width : e.params.types.length = (slots ts).length then do
          let ⟨_, key⟩ ← e.grouping
          let xs ← (gather fun i : Fin e.params.types.length => get ((slots ts).get (i.cast width))).toOption
          let ks := fun i => (xs i).val
          if agree : ∀ i, TupleShape.lower (ks i) = actual e args ok i then
            return ⟨_, .binding ok ks ht hb hs key width (fun i => (xs i).property) agree⟩
          else none
        else none
      else none
  else none

def typeKeys (ns : Namespace) (ps : List String) :
    Nat → (t : Surface.Ty) → Option {a // TypeOf ns ps t.val a}
  | 0, _ => none
  | fuel+1, ⟨span, t⟩ =>
    let go := typeKeys ns ps fuel
    match t with
    | .paren t => do
      let ⟨k, h⟩ ← go t
      return ⟨k, .paren h⟩
    | .arrow t u => do
      let ⟨a, h⟩ ← go t
      let ⟨b, g⟩ ← go u
      return ⟨.arr a b, .arrow h g⟩
    | .tuple ts =>
      if width : 2 ≤ ts.length then do
        let xs ← (gather (fun i : Fin ts.length =>
          (go (ts.get i)).elim (reject span "unknown tuple grouping") Except.ok)).toOption
        let ks := fun i => (xs i).val
        return ⟨_, .tuple ks width (fun i => (xs i).property)⟩
      else none
    | .app p [u] =>
      if h : components p = ["list"] then do
        let ⟨a, g⟩ ← go u
        return ⟨.list a, .list h g⟩
      else clearType ns ps (fuel+1) ⟨span, .app p [u]⟩ <|> tableKeys ns ps fuel go p [u]
    | .app p ts => clearType ns ps (fuel+1) ⟨span, .app p ts⟩ <|> tableKeys ns ps fuel go p ts
    | t => clearType ns ps (fuel+1) ⟨span, t⟩

def annotation (ns : Namespace) (ps : List String) (fuel : Nat) (t : Surface.Ty) (a : Ty ps.length) :
    Option {x : TupleShape.Key a // TypeOf ns ps t.val x.val} := do
  let ⟨k, h⟩ ← typeKeys ns ps fuel t
  pack a k h

/-- Split only as many products as the original source arity requires.
The last component may itself be a tuple. -/
def split {n} : Nat → Ty n → Option (List (Ty n))
  | 1, a => some [a]
  | k+2, .prod a b => (split (k+1) b).map (a :: ·)
  | _, _ => none

/-- Reconstruct boundaries at the supplied carrier. Split the right
spine according to the written arity, including under lists and arrows.
An unknown component cannot choose a flat or nested representation. -/
def boundaries? (ns : Namespace) (ps : List String) :
    Nat → (t : Surface.Ty) → (a : Ty ps.length) → Option {k : TupleShape.Key a // Boundaries ns ps t.val k.val}
  | 0, _, _ => none
  | fuel+1, ⟨sp, t⟩, a =>
    if h : TupleShape.clear a then
      some ⟨TupleShape.ofClear a h, .clear (TupleShape.clear_ordinary h) h⟩
    else
      let go := boundaries? ns ps fuel
      match t, a with
      | .paren t, a => (go t a).map fun k => ⟨k.val, .paren k.property⟩
      | .arrow t u, .arr a b => do
        let x ← go t a
        let y ← go u b
        pack (.arr a b) _ (.arrow x.property y.property)
      | .app p [t], .list a =>
        if name : components p = ["list"] then do
          let x ← go t a
          pack (.list a) _ (.list name x.property)
        else none
      | .tuple ts, a =>
        if width : 2 ≤ ts.length then do
          let args ← split ts.length a
          let get := fun i : Fin ts.length => do
            let b ← args[i.val]?
            let k ← go (ts.get i) b
            return (⟨k.val.val, k.property⟩ : {x // Boundaries ns ps (ts.get i).val x})
          let ks ← (gather fun i => (get i).elim (reject sp "unknown tuple component grouping") Except.ok).toOption
          pack a _ (.tuple (fun i => (ks i).val) width (fun i => (ks i).property))
        else none
      | _, _ => none

/-- Reuse the type derivation from the signature check whenever grouping
is uniquely determined. Avoid a second pass over ordinary library types. -/
def specification {ns : Namespace} {s : Surface.Scheme} {sig : Signature} (fuel : Nat)
    (h : SpecifiesIn ns s sig) :
    Option {x : Scheme sig.scheme // TypeOf ns sig.params s.body.val x.val} :=
  if clear : TupleShape.clear sig.result then
    some ⟨TupleShape.ofClear _ clear, .clear h.2.2 clear⟩
  else annotation ns sig.params fuel s.body sig.result

end Silmaril.Logic.Lem.Elaboration.Shape
