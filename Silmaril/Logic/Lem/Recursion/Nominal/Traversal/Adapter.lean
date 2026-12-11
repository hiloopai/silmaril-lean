module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Source
public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Thms
public import Silmaril.Logic.Lem.Standard.Defs

/-! # A Standard component for nested nominal recursion -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal
open Core Elaboration
open Datatype.Adapter (Schema)

abbrev Tree.schema (a : Tree) : Schema := ⟨a.header, a.group⟩
abbrev All.scheme : Scheme := ⟨1, ty elem⟩

/-- Only a proposal. Admission compares the complete ordered schema,
including the family index in the recursive position. -/
def tree? : Schema → Option Tree
  | ⟨⟨path, [name], 0, 0, old⟩, G⟩ => do
    let [.inl ([l, n], [[.atom p], [.list (.prod (.atom t) (.member _))]])] :=
      Datatype.Shape.shape G | none
    let .arr x .bool := p.val | none
    if valid : Datatype.Template.Uses old x then
      return ⟨path, name, l, n, old, x, t.val, valid, t.property⟩
    else none
  | _ => none

variable {t : Surface.Target} (P : Datatype.Adapter.Prepared)

structure Layout (s : Scope) (d : Surface.DeclNode) (t : Surface.Target) where
  tree : Tree
  name : String
  site : Site t s tree name d
  different : tree.leaf ≠ tree.node
  registered : ∃ g ∈ P.families, g.schema = tree.schema

def layout? (s : Scope) (d : Surface.DeclNode) (t : Surface.Target) : Option (Layout P s d t) := do
  let .value (.recursive _ [⟨.function _ [_, _], none,
    ⟨_, .cases (some _) [(⟨_, .app path [_]⟩, _), _]⟩⟩]) := d | none
  let k ← Datatype.Adapter.ctorKey s.visible path
  P.families.attach.findSome? fun g => do
    guard (g.val.schema.header.modulePath == k.dropLast)
    let a ← tree? g.val.schema
    let x ← site? t s a d
    letI : DecidableEq Schema := Schema.layoutEq
    if ok : g.val.schema = a.schema ∧ a.leaf ≠ a.node then
      return ⟨a, x.val, x.property, ok.2, g.val, g.property, ok.1⟩
    else none

theorem Layout.realizes {s d} (x : Layout P s d t) : x.tree.group.Realizes P.types := by
  obtain ⟨g, mem, e⟩ := x.registered
  exact (congrArg (fun z : Schema => z.group.Realizes P.types) e).mp (P.realizes g mem)

/-- A specification on both actual exports. In particular the right
side of the node equation calls the linked polymorphic symbol. -/
structure Exports (v : Elaboration.Frame) (k : Elaboration.Key) (a : Tree) where
  h : a.group.Realizes v.types
  all : v.frag.Const All.scheme
  fn : v.frag.Const a.scheme
  foundAll : v.lookup All.key = some ⟨_, all⟩
  found : v.lookup k = some ⟨_, fn⟩
  traversal : ∀ δ p xs, v.runtime _ all δ p xs = List.all xs p
  equations : ∀ δ, letI := v.types
    a.Equations h δ (v.runtime _ all (fun _ => a.edge.denote δ)) (v.runtime _ fn δ)

private local instance {n : Nat} {α : Type} [DecidableEq α] : DecidableEq (Fin n → α) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) funext_iff.symm

deriving instance DecidableEq for Tree

/-- An unnamed structural fold, present only for realized layouts. The
saved body can be compared in a later world without evaluating a tree. -/
def basis (D : TypeModel) : Basis D where
  frag := ⟨fun s => {a : Tree // a.scheme = s ∧ a.group.Realizes D}⟩
  symbolEq := .ofDecidable (fun s => (inferInstance : DecidableEq {a : Tree // a.scheme = s ∧ a.group.Realizes D}))
  reference s c := c.property.1 ▸ c.val.run c.property.2

/-- The declaration may use only prior constructors at exactly the
allocated field types and a prior, typed traversal. -/
def Imports (v : Elaboration.Frame) (a : Tree) : Prop :=
  (v.lookup (a.path ++ [a.leaf])).map Sigma.fst = some ⟨0, a.result.arr a.self⟩ ∧
  (v.lookup (a.path ++ [a.node])).map Sigma.fst = some ⟨0, a.edge.list.arr a.self⟩ ∧
  ∃ g : v.frag.Const All.scheme, v.lookup All.key = some ⟨_, g⟩ ∧
    ∀ δ p xs, v.runtime _ g δ p xs = List.all xs p

theorem reverse_arrow {x y p q : Ty 0}
    (h : TupleShape.Valid (.arr p q) ∧ TupleShape.lower (.arr p q) = .arr x y) :
    TupleShape.Valid (.arr q p) ∧ TupleShape.lower (.arr q p) = .arr y x :=
  ⟨(Bool.and_comm _ _).trans h.1, congrArg₂ Ty.arr (Ty.arr.inj h.2).2 (Ty.arr.inj h.2).1⟩

/-- The leaf constructor has type `predicate → tree`. Reverse only
this outer arrow, retaining any frozen grouping inside the predicate. -/
def Tree.grouping? (a : Tree) (ns : Namespace) : Option Shape.Binding := do
  let key ← ns.schemeKey (a.path ++ [a.leaf]) ⟨0, a.result.arr a.self⟩
  match key with
  | ⟨.arr p t, h⟩ => return ⟨a.scheme, .arr t p, reverse_arrow h⟩
  | _ => none

def Layout.publication {P s d} (x : Layout P s d t) : Publication where
  values := [x.name]
  schemeKeys := (x.tree.grouping? s.visible).toList.map (x.name, ·)

/-- The published key contains the very predicate shape visible at the
recursive clause, even when distinct shapes lower to the same carrier. -/
theorem Layout.grouping_of_leaf {P s d} (x : Layout P s d t) {p q : Ty 0} {h}
    (key : s.visible.schemeKey (x.tree.path ++ [x.tree.leaf]) ⟨0, x.tree.result.arr x.tree.self⟩ =
      some ⟨.arr p q, h⟩) :
    ∃ h', x.publication.schemeKeys = [(x.name, ⟨x.tree.scheme, .arr q p, h'⟩)] := by
  unfold Layout.publication Tree.grouping?
  rw [key]
  exact ⟨reverse_arrow h, rfl⟩

def rules (t : Surface.Target) : Elaboration.Rules where
  target := t
  basis := basis
  declaration w s d pub v := ∃ x : Layout P s d.val t,
    pub = x.publication ∧ w.lookup (s.key x.name) = none ∧ w.familyAt (s.key x.name) = none ∧
    Imports w x.tree ∧ Nonempty (Exports v (s.key x.name) x.tree)

variable {P} {w : World} {k : Elaboration.Key} {a : Tree}

def body {D : TypeModel} {F : Fragment} (m : Hom (basis D).frag F) (h : a.group.Realizes D) :
    Elaboration.Body F a.scheme :=
  Indreln.Binders.global (m _ ⟨a, rfl, h⟩)

theorem body_value {D : TypeModel} {hd : w.types = D}
    (i : @Pattern.Includes D _ _ (w.runtimeAt hd) (basis D).reference)
    (h : a.group.Realizes D) (δ : TyEnv 0) :
    @Term.value _ w.types _ _ w.runtime (body i.hom h) δ = a.run (hd.symm ▸ h) δ := by
  subst D
  let _ := w.types
  exact (eq_of_heq ((Ref.mk _ (i.hom _ ⟨a, rfl, h⟩) Ty.param).eval_term a.type.subst_id w.runtime δ _)).trans
    (congrFun (congrFun (congrFun i.agrees _) ⟨a, rfl, h⟩) δ)

def exports {D : TypeModel} {hd : w.types = D}
    (i : @Pattern.Includes D _ _ (w.runtimeAt hd) (basis D).reference) (h : a.group.Realizes D)
    (free : w.lookup k = none) (g : All.Resolved w) :
    Exports (w.extend k a.scheme (body i.hom h)).frame k a where
  h := hd.symm ▸ h
  fn := .inr .fresh
  all := .inl g.val.sym
  found := ite_eq_left rfl
  foundAll := (Extension.add w k a.scheme (body i.hom h) free).lookup g.val.found
  traversal := g.property
  equations δ :=
    letI := w.types
    let α : TyEnv 1 := fun _ => a.edge.denote δ
    (body_value i h δ).symm ▸ a.equations (hd.symm ▸ h) δ (g.val.value α) (g.property α)

variable {r : Elaboration.Rules}

def hooks (P : Datatype.Adapter.Prepared) (inc : Component (rules P t) r P.types) : Hooks (some r) P.types where
  plan target s d := (layout? P s d.val target).map fun x => .ok x.publication
  install w hr hd s d pub _ := (layout? P s d.val t).map fun (x : Layout P s d.val t) => do
    have on : w.rules.isSome := by simp [hr]
    let some g := All.check? w on | reject d.span "cannot certify the scoped List.all traversal"
    let some l := Library.Lists.Inline.Check.resolve w (x.tree.path ++ [x.tree.leaf]) (x.tree.result.arr x.tree.self)
      | reject d.span "expected the predicate constructor at its declared type"
    let some n := Library.Lists.Inline.Check.resolve w (x.tree.path ++ [x.tree.node]) (x.tree.edge.list.arr x.tree.self)
      | reject d.span "expected the child list constructor at its declared type"
    if ok : pub = x.publication ∧ w.lookup (s.key x.name) = none ∧ w.familyAt (s.key x.name) = none then
      letI := P.types
      let i := inc.includes hr hd
      let h := x.realizes P
      let e := Extension.add w (s.key x.name) x.tree.scheme (body i.hom h) ok.2.1
      return ⟨_, e, _, hr, inc.rules.2.2.1 _ _ _ _ _ ⟨x, ok.1, ok.2.1, ok.2.2,
        ⟨congrArg (Option.map Sigma.fst) l.found, congrArg (Option.map Sigma.fst) n.found,
          g.val.sym, g.val.found, g.property⟩, ⟨exports i h ok.2.1 g⟩⟩⟩
    else reject d.span "conflicting predicate tree declaration"

variable (p : Standard.Prepared t)

def extend (std : Component p.rules r p.types) (base : Adapter r p.types) :
    Adapter ((rules p.groups t).union r std.rules.1) p.types :=
  fun _ inc =>
    let left := (Component.left (a := rules p.groups t) std.rules.1).trans inc
    let right := (Component.right (a := rules p.groups t) std.rules.1).trans inc
    (hooks p.groups left).orElse (base _ right)

def adapter : Adapter ((rules p.groups t).union p.rules rfl) p.types :=
  extend p (.refl p.rules) p.adapter

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal
