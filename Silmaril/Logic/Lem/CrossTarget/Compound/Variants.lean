module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Check
public import Silmaril.Logic.Lem.Standard.Variant.Thms
import Silmaril.Proofs.Logic.Lem.CrossTarget.Compound.Variants

/-! # Matching observations of jointly interpreted nominal data -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Compound

open Core Elaboration
variable {ss : Sources} {t : Surface.Target} {m : Bool} {D E : TypeModel} {s : Scheme}

/-- Project the datatype operations available in the final linked frame,
including unnamed pattern destructors. -/
def views (d : Standard.Linked t ss) : Datatype.Adapter.Views d.prepared.groups (world d).frame :=
  let p := d.prepared
  let owner := (Component.left (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns t p.types) rfl).trans
    (p.casePart (p.syntaxPart p.expressionPart))
  (p.views owner _ d.development.files.extension.rules_eq d.development.files.extension.types_eq).data

open Datatype.Adapter (Primitive IndexedPrimitive)

/-- Transport only realization proofs. Keep layouts, tags, fields and
sizes available for kernel comparison even with non-reflexive proofs. -/
def move (e : D = E) : Primitive D s ⊕ IndexedPrimitive D s → Primitive E s ⊕ IndexedPrimitive E s
  | .inl ⟨g, x⟩ => .inl ⟨⟨g.val, e ▸ g.property⟩, x⟩
  | .inr ⟨g, x⟩ => .inr ⟨⟨g.val, e ▸ g.property⟩, x⟩

theorem move_agrees (e : D = E) (x : Primitive D s ⊕ IndexedPrimitive D s) :
    HEq ((Datatype.Adapter.basis D).reference s x) ((Datatype.Adapter.basis E).reference s (move e x)) := by
  cases e; cases x <;> rfl

section
variable (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle ss)
  (types : (world hol).types = (world isa).types)

/-- A candidate for one operation at any size assignment, including a
member of an indexed group. Both actual symbols still need to match. -/
def nominalOf (x : Primitive (world hol).types s ⊕ IndexedPrimitive (world hol).types s) :
    Pair (world hol) (world isa) :=
  letI := (world hol).types
  let l := (views hol).includes
  let a := l.hom s x
  have left := congrFun (congrFun l.agrees s) x
  letI := (world isa).types
  let r := (views isa).includes
  let y := move types x
  have right := congrFun (congrFun r.agrees s) y
  ⟨s, a, r.hom s y, (heq_of_eq left).trans ((move_agrees types x).trans (heq_of_eq right.symm))⟩

open Datatype.Adapter (Schema scheme)
open Standard.Variant (Exported)

/-- Published constructors can have different identities from primitives
in the initial basis. Their complete curried functions still agree. -/
theorem constructors {l r : World} (eq : l.types = r.types)
    {g : Schema} {i : g.header.Index} {c : g.group.Tag i} {name : String}
    (a : Exported l g) (j : Exported r g) (size : g.header.lengths = 0)
    (tag : (g.group.body i).constructorName c = some name)
    {x : l.frag.Const (scheme g.group i c)} {y : r.frag.Const (scheme g.group i c)}
    (left : l.lookup (g.header.modulePath ++ [name]) = some ⟨_, x⟩)
    (right : r.lookup (g.header.modulePath ++ [name]) = some ⟨_, y⟩) :
    HEq (l.runtime _ x) (r.runtime _ y) :=
  Proofs.constructors eq a j size tag left right

def constructorOf? (g : Schema) (size : g.header.lengths = 0)
    (left : Exported (world hol) g) (right : Exported (world isa) g)
    (i : g.header.Index) (c : g.group.Tag i) : Option (Pair (world hol) (world isa)) := do
  let name ← ((g.group.body i).constructorName c).attach
  let key := g.header.modulePath ++ [name.val]
  let x ← Shallow.value? hol.development key (scheme g.group i c)
  let y ← Shallow.value? isa.development key (scheme g.group i c)
  if h : x.key = key ∧ y.key = key then
    return ⟨_, x.symbol, y.symbol, constructors types left right size name.property
      ((congrArg (world hol).lookup h.1.symm).trans x.found)
      ((congrArg (world isa).lookup h.2.symm).trans y.found)⟩
  else none

/-- Recover public constructors of a singleton top-level variant only
after checking the source declaration and both allocated schemas. -/
def publishedOf (g : Schema) (size : g.header.lengths = 0) : List (Pair (world hol) (world isa)) :=
  if ok : g.header.modulePath ≠ ["Machine_word"] ∧ hol.source.inputs.any (Standard.Variant.declares g) ∧
      Standard.Variant.Unique hol.prepared.groups g ∧ Standard.Variant.Unique isa.prepared.groups g then
    let l := Standard.Variant.exported hol g ok.2.1 ok.1 ok.2.2.1
    have inputs := Except.ok.inj (hol.source.parsed.symm.trans isa.source.parsed)
    let r := Standard.Variant.exported isa g (inputs ▸ ok.2.1) ok.1 ok.2.2.2
    (List.finRange g.header.names.length).flatMap fun i =>
      (List.finRange (g.group.body i).count).filterMap (constructorOf? hol isa types g size l r i)
  else []

/-- Enumerate regular, unsized observations. Keep the named
constructor and the unnamed pattern operations as separate entries. -/
def variantsOf : List (Pair (world hol) (world isa)) :=
  let p := hol.prepared.groups
  p.families.attach.flatMap fun f =>
    let g : Datatype.Adapter.Schema := f.val.schema
    let G : Datatype.Group g.header := g.group
    if size : g.header.lengths ≠ 0 then [] else
    let h : G.Realizes (world hol).types :=
      (show p.types = (world hol).types from (views hol).types.symm) ▸ p.realizes _ f.property
    publishedOf hol isa types g (not_ne_iff.mp size) ++ (List.finRange g.header.names.length).flatMap fun i =>
      (List.finRange (G.body i).count).flatMap fun c =>
        let pair {a} (o : G.Op Datatype.Adapter.anchor i c a) :=
          nominalOf hol isa types (.inl ⟨⟨g, h⟩, .op _ i c o⟩)
        let extra := if e : (G.layout i c).arity = 0 then [pair (.literal e)]
          else (List.finRange (G.layout i c).arity).flatMap fun j => [pair (.get j), pair (.set j)]
        [pair .ctor, pair .test, pair .make, pair .select] ++ extra

end

variable (b : Linked ss m) (types : (world b.hol).types = (world b.isa).types)

/-- Joint clients keep the original consistency and coverage checks. -/
def nominal (x : Primitive (world b.hol).types s ⊕ IndexedPrimitive (world b.hol).types s) :=
  nominalOf b.hol b.isa types x

def constructor? := constructorOf? b.hol b.isa types
def published := publishedOf b.hol b.isa types
def variants := variantsOf b.hol b.isa types

end Silmaril.Logic.Lem.CrossTarget.Compound
