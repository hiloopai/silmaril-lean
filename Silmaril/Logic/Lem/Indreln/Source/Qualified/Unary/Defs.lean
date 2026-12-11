module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Thms

/-! # Forward one lexical dictionary to a visible predicate at every size -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary
open Core Reconstruction.Expression
open Elaboration (World Namespace)
variable {w : World} {c : Context w} {ns : Namespace} {m : Surface.Relation}

/-- A unary relation with one ordered requirement. No constraint on the
number of lengths, range clauses, or fields in its dictionary. -/
structure Domain (c : Context w) (ns : Namespace) (m : Surface.Relation) where
  base : Numeric.Source.Signature
  arg : base.params.Ty
  need : Numeric.Class.Need base
  typed : Numeric.Source.SpecifiesIn ns (Classes.Source.withoutClasses m.scheme) (withBody base (.arr arg .bool))
  classes : Numeric.Class.Qualified.Constraints (c.lookup ns) base (Classes.Source.predicates m.scheme) [need]
  plain : generates [m] = false
  populated : ∃ ν, Numeric.Satisfies base.scheme.ranges ν

variable (b : Domain c ns m)

def Domain.header : Headers ns (c.lookup ns) [m] where
  base := b.base
  args _ := [b.arg]
  needs := [b.need]
  required := by simp
  distinct := by simp
  typed i := by cases Fin.eq_zero i; exact b.typed
  classes i := by cases Fin.eq_zero i; exact b.classes
  predicates := b.plain

/-- Store both occurrences of the bound variable, with their spans. -/
structure Row where
  label : Surface.Name
  binder : Surface.Name
  guardSpan : Surface.Span
  fnSpan : Surface.Span
  fn : Surface.Path
  varSpan : Surface.Span
  first : Surface.Name
  target : Surface.Name
  argSpan : Surface.Span
  last : Surface.Name

def Row.source (r : Row) : Surface.Rule :=
  ⟨r.label, [(r.binder, none)],
    ⟨r.guardSpan, .app ⟨r.fnSpan, .ident r.fn⟩ ⟨r.varSpan, .ident ⟨r.first, []⟩⟩⟩,
    r.target, [⟨r.argSpan, .ident ⟨r.last, []⟩⟩]⟩

def locals (r : Row) := [r.binder.val, b.need.name, m.name.val]

structure Guard (r : Row) where
  target : r.target.val = m.name.val
  distinct : (locals b r).Nodup
  free : (locals b r).finIdxOf? r.fn.root.val = none
  first : r.first.val = r.binder.val
  last : r.last.val = r.binder.val
  head : Numeric.Class.Qualified.Head w c.notes ns r.fn b.base
  result : head.result = .arr b.arg .bool
  single : head.sig.needs.length = 1
  forward : ∀ i, b.header.forwards head i (0 : Fin 1) ∧ head.domain i = b.need.dict

variable {b} {r : Row} (u : Guard b r) (v : b.header.Index)

abbrev scope := (b.header.inputs v).ctx (r := r.source) (b.header.sig v) (fun _ => b.arg.erase v.val)

def Guard.slots : Binders.Ren (u.head.domains v.val) (scope (r := r) v) :=
  fun i => ⟨(1 : Fin 3), congrArg (·.erase v.val) (u.forward i).2.symm⟩

def Guard.use : b.header.FamilyForm v
    ⟨locals b r, scope (r := r) v, .ident r.fn, .arr (b.arg.erase v.val) .bool⟩ Fin.elim0 :=
  .use u.head (u.slots v) (fun _ => (0 : Fin 1)) (congrArg (·.erase v.val) u.result) u.free (fun i =>
    ⟨(u.forward i).1, by
      have h : r.binder.val ≠ b.need.name := fun eq => (List.nodup_cons.mp u.distinct).1 (by simp [eq])
      change (locals b r).finIdxOf? b.need.name = some (1 : Fin 3)
      simp [locals, List.finIdxOf?_cons, h], rfl⟩)

def var (x : Surface.Name) (h : x.val = r.binder.val) :
    Tree w.lookup ns b.header.params.types (b.header.forms v) (locals b r) (scope (r := r) v)
      (.ident ⟨x, []⟩) (b.arg.erase v.val) :=
  .var (ls := locals b r) (p := ⟨x, []⟩) (i := (0 : Fin 3)) rfl (by simp [locals, List.finIdxOf?_cons, h])

def Guard.rule : Positive.RuleTree w ns b.header.params.types [m] (b.header.sig v)
    (b.header.annotation v) (b.header.forms v) r.source (b.header.inputs v) where
  locals _ := b.arg.erase v.val
  distinct := u.distinct
  annotations i _ h := by cases Fin.eq_zero i; cases h
  member := 0
  target := u.target
  arity := rfl
  premise := .app (.form (.inr (u.use v)) (fun i => i.elim0)) (var v r.first u.first)
  args j := by cases Fin.eq_zero j; exact var v r.last u.last

def Guard.family : Family w c ns [m] [r.source] where
  header := b.header
  populated := let ⟨ν, ok⟩ := b.populated; ⟨⟨ν, ok⟩⟩
  group v := {
    nonempty := by simp, members := by simp, labels := by simp
    rule k := by cases Fin.eq_zero k; exact u.rule v
    covers i := by cases Fin.eq_zero i; exact ⟨(0 : Fin 1), rfl⟩ }
  meets _ k := by
    cases Fin.eq_zero k
    exact ⟨⟨⟨trivial, fun i => i.elim0⟩, trivial⟩, fun j => by cases Fin.eq_zero j; trivial⟩

/-- The visible method specialized at the declared assignments and
applied to the actual dictionary. -/
def Guard.method {T : TypeModel} (M : @Model T w.frag) (δ : TyEnv b.base.params.types.length)
    (ds : b.header.Dictionaries (T := T) v δ) : Val δ (.arr (b.arg.erase v.val) .bool) :=
  let eq : u.head.result.erase v.val = .arr (b.arg.erase v.val) .bool := congrArg (·.erase v.val) u.result
  eq ▸ u.head.value v.val v.property M δ
    (fun i => (u.slots v i).property ▸ ds (0 : Fin 1))

end Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary
