module

public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Expression

/-! # A complete, annotated nominal match in the original source -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Collect
open Elaboration Surface
open Ranked.Accumulator (grouped)
open Datatype.Adapter (ctorKey)

variable {v : Variant} {b : Core.Ty 0} {c : v.tag} (ns : Namespace) (f parent : String)

abbrev Row := Pattern × Expr

/-- The original row binds exactly the constructor's fields. A simple
parameter cannot conceal a restriction or a nullary constructor. -/
inductive Arm (row : Row) : Clause v b c → Prop where
  | mk {p args u} (names : v.slot c → String) (size : (v.slots c).arity = args.length) :
    Spine.rowPattern row.1.val = .app p args → ctorKey ns p = some (v.path ++ [v.names.get c]) →
    (∀ j, Traversal.binder ns (args.get (j.cast size)) = some (names j)) →
    (f :: parent :: List.ofFn names).Nodup →
    Lowers ⟨ns, f, parent, names⟩ (grouped row.2.val) u → Arm row u

/-- Recover every binder of a constructor pattern at its declared position. -/
def binders? (args : List Pattern) {n} (size : n = args.length) :
    Option ((j : Fin n) → {x // Traversal.binder ns (args.get (j.cast size)) = some x}) :=
  (Datatype.Source.collect fun j : Fin n =>
    (Traversal.binder ns (args.get (j.cast size))).attach.elim
      (reject (args.get (j.cast size)).span "expected a constructor argument binder") Except.ok).toOption

def arm? (row : Row) : Option {u : Clause v b c // Arm ns f parent row u} := do
  match pat : Spine.rowPattern row.1.val with
  | .app p args =>
    if size : (v.slots c).arity = args.length then
      let names ← binders? ns args size
      let bs := fun j => (names j).val
      if ok : ctorKey ns p = some (v.path ++ [v.names.get c]) ∧ (f :: parent :: List.ofFn bs).Nodup then
        let ⟨u, h⟩ ← lower? (v := v) (b := b) (c := c) ⟨ns, f, parent, bs⟩
          (row.2.span.stop.offset + 1) (grouped row.2.val)
        return ⟨u, .mk bs size pat ok.1 (fun j => (names j).property) ok.2 h⟩
      else none
    else none
  | _ => none

/-- Each declared constructor occurs once in declaration order. Both
annotations are interpreted in the original lexical namespace. -/
inductive Site (t : Target) (s : Scope) (p : Program) : String → DeclNode → Prop where
  | mk {ts fn param x a result i e rows} (size : p.variant.names.length = rows.length) :
    selected t ts → s.available fn.val → s.visible.values.lookup fn.val = none →
    simple param = some (x, some a) → s.visible.constructorAt [x.val] = none →
    TypeIn s.visible [] a.val p.variant.self → TypeIn s.visible [] result.val p.item.list →
    TupleShape.clear p.item → Traversal.localName e = some x.val →
    p.variant.names.Nodup → p.variant.names ≠ [] →
    (∀ c, Arm s.visible fn.val x.val (rows.get (c.cast size)) (p.clauses c)) →
    Site t s p fn.val (.value (.recursive ts [⟨.function fn [param], some result,
      ⟨i, .cases (some e) rows⟩⟩]))

variable (P : Datatype.Adapter.Prepared)

structure Layout (t : Target) (s : Scope) (d : DeclNode) where
  program : Program
  name : String
  site : Site t s program name d
  registered : ∃ g ∈ P.families, g.schema = program.variant.schema

theorem Layout.realizes {t s d} (x : Layout P t s d) : x.program.variant.group.Realizes P.types := by
  obtain ⟨g, hg, eq⟩ := x.registered
  exact (congrArg (fun a : Datatype.Adapter.Schema => a.group.Realizes P.types) eq).mp (P.realizes g hg)

def variant? : Datatype.Adapter.Schema → Option Variant
  | ⟨⟨path, [name], 0, 0, old⟩, g⟩ =>
    match g.body Variant.root with
    | .variant names slots => some ⟨path, name, old, names, slots⟩
    | _ => none
  | _ => none

def layout? (t : Target) (s : Scope) : (d : DeclNode) → Option (Layout P t s d)
  | .value (.recursive ts [⟨.function fn [param], some result, ⟨_, .cases (some e) rows⟩⟩]) =>
    match input : simple param with
    | some (x, some a) => do
      let ns := s.visible
      let domain ← (lowerTypeIn ns [] 256 a).toOption
      let ⟨.list b, out⟩ ← (lowerTypeIn ns [] 256 result).toOption | none
      if start : selected t ts ∧ s.available fn.val ∧ ns.values.lookup fn.val = none ∧
          ns.constructorAt [x.val] = none ∧ TupleShape.clear b ∧ Traversal.localName e = some x.val then
        P.families.attach.findSome? fun g => do
          let v ← variant? g.val.schema
          if size : v.names.length = rows.length then
            let _ : DecidableEq Datatype.Adapter.Schema := Datatype.Adapter.Schema.layoutEq
            if ok : domain.val = v.self ∧ v.names.Nodup ∧ v.names ≠ [] ∧ g.val.schema = v.schema then
              let cs ← (Datatype.Source.collect fun c : v.tag =>
                (arm? (v := v) (b := b) (c := c) ns fn.val x.val (rows.get (c.cast size))).elim
                  (reject a.span "unsupported recursive arm") Except.ok).toOption
              let prog : Program := ⟨v, b, fun c => (cs c).val⟩
              return ⟨prog, fn.val, by
                obtain ⟨sel, avail, free, fresh, clear, scrut⟩ := start
                exact .mk size sel avail free input fresh (ok.1 ▸ domain.property) out clear scrut
                  ok.2.1 ok.2.2.1 (fun c => (cs c).property), g.val, g.property, ok.2.2.2⟩
            else none
          else none
      else none
    | _ => none
  | _ => none

end Silmaril.Logic.Lem.Recursion.Nominal.Collect
