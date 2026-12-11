module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Expression

/-! # Complete signed matches, permuted into datatype order -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual
open Elaboration Surface
open Collect (Row)
open Datatype.Adapter (Prepared Schema)
open Predicate (Subject)

structure Formal (ns : Namespace) (pat : Surface.Pattern) where
  name : Name
  ann : Surface.Ty
  ty : Core.Ty 0
  written : simple pat = some (name, some ann)
  fresh : ns.constructorAt [name.val] = none
  valid : TypeIn ns [] ann.val ty
  clear : TupleShape.clear ty

def formal? (ns : Namespace) (p : Surface.Pattern) : Option (Formal ns p) :=
  match eq : simple p with
  | some (x, some t) => do
    let a ← (lowerTypeIn ns [] 256 t).toOption
    if h : ns.constructorAt [x.val] = none ∧ TupleShape.clear a.val then
      return ⟨x, t, a.val, eq, h.1, a.property, h.2⟩
    else none
  | _ => none

def all? {n} {A : Fin n → Type} (f : (i : Fin n) → Option (A i)) : Option ((i : Fin n) → A i) :=
  (Datatype.Source.collect fun i => (f i).elim (reject default "incomplete traversal") Except.ok).toOption

variable {s : Scope}

structure Form (s : Scope) (b : Binding Expr) where
  fn : Name
  params : List Surface.Pattern
  last : Surface.Pattern
  input : Formal s.visible last
  extra : (j : Fin params.dropLast.length) → Formal s.visible (params.dropLast.get j)
  result : Surface.Ty
  out : Core.Ty 0
  rows : List Row
  written : ∃ loc e, b = ⟨.function fn params, some result, ⟨loc, .cases (some e) rows⟩⟩ ∧
    Traversal.localName e = some input.name.val
  final : params.getLast? = some last
  fresh : s.available fn.val ∧ s.visible.values.lookup fn.val = none
  type : TypeIn s.visible [] result.val out
  clear : TupleShape.clear out

def form? (s : Scope) : (b : Binding Expr) → Option (Form s b)
  | ⟨.function fn params, some result, ⟨_, .cases (some e) rows⟩⟩ => do
    let q ← params.getLast?.attach
    let x ← formal? s.visible q.val
    let xs ← all? fun k => formal? s.visible (params.dropLast.get k)
    let out ← (lowerTypeIn s.visible [] 256 result).toOption
    if h : Traversal.localName e = some x.name.val ∧ (s.available fn.val ∧ s.visible.values.lookup fn.val = none) ∧
        TupleShape.clear out.val then
      return ⟨fn, params, q.val, x, xs, result, out.val, rows, ⟨_, _, rfl, h.1⟩, q.property,
        h.2.1, out.property, h.2.2⟩
    else none
  | _ => none

def Form.pre {b} (f : Form s b) := List.ofFn fun k => (f.extra k).ty

variable {a : Family} {i : a.Id} {c : a.G.Tag i} {bs : List (Binding Expr)}

structure Clause (a : Family) (i : a.Id) (c : a.G.Tag i) (ns : Namespace)
    (params : Fin a.pre.length → String) (parent : String) (row : Row) where
  fields : a.G.Slot i c → String
  binds : Predicate.Binds (a := a.member i) (c := c) ns (a.fn i) parent row fields
  fresh : (Names.all ⟨params, parent, fields⟩).Nodup
  clear : ∀ j, TupleShape.clear (a.G.args Fin.elim0 i c j)
  residual : Expr
  body : Body ns ⟨params, parent, fields⟩ row.2 residual

def clause? (ns : Namespace) (params : Fin a.pre.length → String) (parent : String) (row : Row) :
    Option (Clause a i c ns params parent row) := do
  let f ← Predicate.bind? (a := a.member i) (c := c) ns (a.fn i) parent row
  let u : Names a i c := ⟨params, parent, f.val⟩
  if h : u.all.Nodup ∧ ∀ j, TupleShape.clear (a.G.args Fin.elim0 i c j) then
    let v ← body? ns u 256 row.2
    return ⟨f.val, f.property, h.1, h.2, v.val, v.property⟩
  else none

structure Member (a : Family) (i : a.Id) (s : Scope) (bs : List (Binding Expr)) where
  index : Fin bs.length
  form : Form s (bs.get index)
  name : form.fn.val = a.fn i
  input : form.input.ty = a.self i
  output : form.out = a.out i
  types : form.pre = a.pre
  size : a.pre.length = form.params.dropLast.length
  count : (a.G.body i).count = form.rows.length
  distinct : (List.ofFn (a.member i).key?).Nodup
  clauses : (c : a.G.Tag i) → Clause a i c s.visible
    (fun j => (form.extra (j.cast size)).name.val) form.input.name.val (form.rows.get (c.cast count))

def Member.env (m : Member a i s bs) (c : a.G.Tag i) : Names a i c :=
  ⟨fun j => (m.form.extra (j.cast m.size)).name.val, m.form.input.name.val, (m.clauses c).fields⟩

def member? (a : Family) (i : a.Id) (k : Fin bs.length) (f : Form s (bs.get k)) :
    Option (Member a i s bs) := do
  if eq : f.fn.val = a.fn i ∧ f.input.ty = a.self i ∧ f.out = a.out i ∧ f.pre = a.pre ∧
      a.pre.length = f.params.dropLast.length ∧ (a.G.body i).count = f.rows.length ∧
      (List.ofFn (a.member i).key?).Nodup then
    let size := eq.2.2.2.2.1
    let count := eq.2.2.2.2.2.1
    let cs ← all? fun c : a.G.Tag i =>
      clause? (i := i) (c := c) s.visible (fun j => (f.extra (j.cast size)).name.val)
        f.input.name.val (f.rows.get (c.cast count))
    return ⟨k, f, eq.1, eq.2.1, eq.2.2.1, eq.2.2.2.1, size, count, eq.2.2.2.2.2.2, cs⟩
  else none

/-- One constructor on the left of a curried equation. Parameters
after the constructor contribute to the result function of the fold. -/
structure Equation (a : Family) (i : a.Id) (c : a.G.Tag i) (s : Scope) (bs : List (Binding Expr))
    (post : List (Core.Ty 0)) where
  index : Fin bs.length
  fn : Name
  before : List Surface.Pattern
  after : List Surface.Pattern
  row : Row
  written : bs.get index = ⟨.function fn (before ++ row.1 :: after), none, row.2⟩
  name : fn.val = a.fn i
  fresh : s.available fn.val ∧ s.visible.values.lookup fn.val = none
  inputSize : a.pre.length = before.length
  output : a.out i = Core.Ty.arrows post.get (a.self i)
  outputSize : post.length = after.length
  params : Fin a.pre.length → String
  tail : Fin post.length → String
  prefixNames : ∀ j, Traversal.binder s.visible (before.get (j.cast inputSize)) = some (params j)
  suffixNames : ∀ j, Traversal.binder s.visible (after.get (j.cast outputSize)) = some (tail j)
  clause : Clause a i c s.visible params "#parent" row
  free : (List.ofFn tail ++ Names.all ⟨params, "#parent", clause.fields⟩).Nodup
  noCapture : a.maps → after = []

variable {post : List (Core.Ty 0)}

def Equation.env (e : Equation a i c s bs post) : Names a i c :=
  ⟨e.params, "#parent", e.clause.fields⟩

def Equation.residual (e : Equation a i c s bs post) : Expr :=
  if e.after.isEmpty then e.clause.residual else ⟨e.row.2.span, .lambda e.after e.clause.residual⟩

abbrev Equations (a : Family) (s : Scope) (bs : List (Binding Expr)) (post : List (Core.Ty 0)) :=
  (i : a.Id) → (c : a.G.Tag i) → Equation a i c s bs post

def Equations.positions (e : Equations a s bs post) : List (Fin bs.length) :=
  (List.finRange _).flatMap fun i => List.ofFn fun c => (e i c).index

/-- The permutation is over occurrences in the submitted source.
Even a duplicate equation with an identical right side is counted. -/
inductive Rows (a : Family) (s : Scope) (bs : List (Binding Expr)) where
  | matched (member : (i : a.Id) → Member a i s bs)
      (covers : (List.ofFn fun i => (member i).index).Perm (List.finRange bs.length))
  | split (post : List (Core.Ty 0)) (rows : Equations a s bs post)
      (distinct : ∀ i, (List.ofFn (a.member i).key?).Nodup)
      (covers : rows.positions.Perm (List.finRange bs.length))

def Rows.env (u : Rows a s bs) (i : a.Id) (c : a.G.Tag i) : Names a i c :=
  match u with
  | .matched m _ => (m i).env c
  | .split _ e .. => (e i c).env

def Rows.residual (u : Rows a s bs) (i : a.Id) (c : a.G.Tag i) : Expr :=
  match u with
  | .matched m _ => ((m i).clauses c).residual
  | .split _ e .. => (e i c).residual

variable (P : Prepared)

structure Layout (t : Target) (s : Scope) (d : DeclNode) where
  family : Family
  bs : List (Binding Expr)
  site : ∃ ts, d = .value (.recursive ts bs) ∧ selected t ts
  registered : ∃ g ∈ P.families, g.schema = family.subject.schema
  clear : ∀ i, TupleShape.clear (family.scheme i).body
  rows : Rows family s bs

theorem Layout.realizes {t d} (x : Layout P t s d) : x.family.G.Realizes P.types := by
  obtain ⟨g, hg, eq⟩ := x.registered
  exact (congrArg (fun a : Schema => a.group.Realizes P.types) eq).mp (P.realizes g hg)

def layout? (t : Target) (s : Scope) : (d : DeclNode) → Option (Layout P t s d)
  | .value (.recursive ts bs) =>
    if active : selected t ts then do
      let fs ← all? fun j => form? s (bs.get j)
      P.families.attach.findSome? fun g => do
        guard (g.val.schema.header.names.length == bs.length)
        let ⟨u, h⟩ ← (Predicate.subjects g.val.schema).head?
        let pos ← all? fun i : u.header.Index =>
          (List.finRange bs.length).find? fun k => (fs k).input.ty == u.header.self Fin.elim0 i
        -- Direct recursion has no dependency on the traversal library.
        [false, true].findSome? fun maps => do
          let a : Family := ⟨u, fun i => (fs (pos i)).fn.val, (fs (pos u.root)).pre, fun i => (fs (pos i)).out, maps⟩
          let ms ← all? fun i : a.Id => member? a i (pos i) (fs (pos i))
          if ok : (∀ i, TupleShape.clear (a.scheme i).body) ∧
              (List.ofFn fun i => (ms i).index).Perm (List.finRange bs.length) then
            return ⟨a, bs, ⟨ts, rfl, active⟩, ⟨g.val, g.property, h⟩, ok.1, .matched ms ok.2⟩
          else none
    else none
  | _ => none

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual
