module

public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Expression

/-! # Admission of a complete predicate on a ground nominal variant -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate
open Elaboration Surface
open Collect (Row Locals)
open Ranked.Accumulator (grouped)
open Datatype.Adapter (Schema Prepared ctorKey)

variable {a : Subject} {c : a.tag} (ns : Namespace) (f x : String)

structure Binds (row : Row) (bs : a.slot c → String) : Prop where
  head : ∃ path args key, Spine.rowPattern row.1.val = .app path args ∧ a.key? c = some key ∧
    ctorKey ns path = some key ∧ ∃ size : (a.group.layout a.root c).arity = args.length,
      ∀ j, Traversal.binder ns (args.get (j.cast size)) = some (bs j)
  fresh : (f :: x :: List.ofFn bs).Nodup

def bind? (row : Row) : Option {bs : a.slot c → String // Binds ns f x row bs} := do
  match pat : Spine.rowPattern row.1.val with
  | .app path args =>
    let k ← (a.key? c).attach
    if size : (a.group.layout a.root c).arity = args.length then
      let names ← Collect.binders? ns args size
      let bs := fun j => (names j).val
      if h : ctorKey ns path = some k.val ∧ (f :: x :: List.ofFn bs).Nodup then
        return ⟨bs, ⟨path, args, k.val, pat, k.property, h.1, size, fun j => (names j).property⟩, h.2⟩
      else none
    else none
  | _ => none

def Arm (row : Row) {prior} (u : Clause a prior c) : Prop :=
  ∃ bs, Binds ns f x row bs ∧ Lowers ⟨ns, f, x, bs⟩ (grouped row.2.val) u

inductive Site (t : Target) (s : Scope) (p : Program) : String → DeclNode → Prop where
  | mk {ts fn param x ty result i e rows}
    (size : (p.subject.group.body p.subject.root).count = rows.length) :
    selected t ts → s.available fn.val → s.visible.values.lookup fn.val = none →
    simple param = some (x, some ty) → s.visible.constructorAt [x.val] = none →
    TypeIn s.visible [] ty.val p.subject.self → TypeIn s.visible [] result.val .bool →
    Traversal.localName e = some x.val → TupleShape.clear (domain p.prior) →
    (List.ofFn p.subject.key?).Nodup → rows ≠ [] →
    (∀ c, Arm s.visible fn.val x.val (rows.get (c.cast size)) (p.clauses c)) →
    Site t s p fn.val (.value (.recursive ts [⟨.function fn [param], some result,
      ⟨i, .cases (some e) rows⟩⟩]))

variable (P : Prepared)

structure Layout (t : Target) (s : Scope) (d : DeclNode) where
  program : Program
  name : String
  site : Site t s program name d
  registered : ∃ g ∈ P.families, g.schema = program.subject.schema

theorem Layout.realizes {t s d} (x : Layout P t s d) : x.program.subject.group.Realizes P.types := by
  obtain ⟨g, hg, eq⟩ := x.registered
  exact (congrArg (fun a : Schema => a.group.Realizes P.types) eq).mp (P.realizes g hg)

def subjects : (s : Schema) → List {a : Subject // s = a.schema}
  | ⟨⟨path, names, 0, 0, old⟩, g⟩ => (List.finRange _).map fun i => ⟨⟨path, names, old, g, i⟩, rfl⟩
  | _ => []

def layout? (t : Target) (s : Scope) : (d : DeclNode) → Option (Layout P t s d)
  | .value (.recursive ts [⟨.function fn [param], some result, ⟨_, .cases (some e) rows⟩⟩]) =>
    match input : simple param with
    | some (x, some ty) => do
      let ns := s.visible
      let dom ← (lowerTypeIn ns [] 256 ty).toOption
      let ⟨.bool, out⟩ ← (lowerTypeIn ns [] 256 result).toOption | none
      if start : selected t ts ∧ s.available fn.val ∧ ns.values.lookup fn.val = none ∧
          ns.constructorAt [x.val] = none ∧ Traversal.localName e = some x.val ∧ rows ≠ [] then
        P.families.attach.findSome? fun g => (subjects g.val.schema).findSome? fun ⟨a, reg⟩ => do
          if size : (a.group.body a.root).count = rows.length then
            if ok : dom.val = a.self ∧ (List.ofFn a.key?).Nodup then
              let row := fun c : a.tag => rows.get (c.cast size)
              let bs ← (Datatype.Source.collect fun c : a.tag =>
                (bind? (a := a) (c := c) ns fn.val x.val (row c)).elim
                  (reject ty.span "expected an exhaustive constructor match") Except.ok).toOption
              let env := fun c => Locals.mk ns fn.val x.val (bs c).val
              let rhs := fun c => grouped (row c).2.val
              let prior := (List.finRange _).findSome? fun c : a.tag => prior? (a := a) (c := c) (env c) 256 (rhs c)
              if clear : TupleShape.clear (domain prior) then
                let cs ← (Datatype.Source.collect fun c : a.tag =>
                  (lower? (a := a) (p := prior) (c := c) (env c) 256 (rhs c)).elim
                    (reject ty.span "unsupported predicate arm") Except.ok).toOption
                let p : Program := ⟨a, prior, fun c => (cs c).val⟩
                return ⟨p, fn.val, by
                  obtain ⟨sel, avail, free, fresh, scrut, ne⟩ := start
                  exact .mk size sel avail free input fresh (ok.1 ▸ dom.property) out scrut clear ok.2 ne
                    (fun c => ⟨_, (bs c).property, (cs c).property⟩), g.val, g.property, reg⟩
              else none
            else none
          else none
      else none
    | _ => none
  | _ => none

end Silmaril.Logic.Lem.Recursion.Nominal.Predicate
