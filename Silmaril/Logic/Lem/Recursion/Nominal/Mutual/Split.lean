module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Source
public import Silmaril.Logic.Lem.Classes.Adapter.Grouped

/-! # Recursive equations with a constructor in the argument list

These declarations have no annotations. The constructor identifies
the sort. A field used in a binary operation or a recorded domain
of an earlier application may suggest a ground parameter type. The
installer must still check every right side at the proposed scheme.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split
open Elaboration Surface
open Datatype.Adapter (Prepared ctorKey)
open Predicate (Subject)
open Traversal (localName binder)

structure Pivot (xs : List Surface.Pattern) where
  before : List Surface.Pattern
  pat : Surface.Pattern
  after : List Surface.Pattern
  joined : xs = before ++ pat :: after
  key : Elaboration.Key

def pivot? (ns : Namespace) : (xs : List Surface.Pattern) → Option (Pivot xs)
  | [] => none
  | x :: xs =>
    if (binder ns x).isSome then do
      let u ← pivot? ns xs
      return ⟨x :: u.before, u.pat, u.after, congrArg (x :: ·) u.joined, u.key⟩
    else do
      let .app p _ := Spine.rowPattern x.val | none
      return ⟨[], x, xs, rfl, ← ctorKey ns p⟩

structure Arm (b : Binding Expr) where
  fn : Name
  params : List Surface.Pattern
  pivot : Pivot params
  rhs : Expr
  eqn : b = ⟨.function fn params, none, rhs⟩

def arm? (ns : Namespace) : (b : Binding Expr) → Option (Arm b)
  | ⟨.function fn ps, none, rhs⟩ => do return ⟨fn, ps, ← pivot? ns ps, rhs, rfl⟩
  | _ => none

variable {bs : List (Binding Expr)} {a : Family} {i : a.Id} {c : a.G.Tag i}

def equation? (s : Scope) (post : List (Core.Ty 0)) (k : Fin bs.length) (u : Arm (bs.get k)) :
    Option (Equation a i c s bs post) := do
  let p := u.pivot
  if ok : u.fn.val = a.fn i ∧ (s.available u.fn.val ∧ s.visible.values.lookup u.fn.val = none) ∧
      a.pre.length = p.before.length ∧ a.out i = Core.Ty.arrows post.get (a.self i) ∧
      post.length = p.after.length ∧ (a.maps → p.after = []) then
    let left ← Collect.binders? s.visible p.before ok.2.2.1
    let right ← Collect.binders? s.visible p.after ok.2.2.2.2.1
    let pre := fun j => (left j).val
    let tail := fun j => (right j).val
    let row := (p.pat, u.rhs)
    let b ← clause? (i := i) (c := c) s.visible pre "#parent" row
    if fresh : (List.ofFn tail ++ Names.all ⟨pre, "#parent", b.fields⟩).Nodup then
      have wrote := u.eqn.trans (congrArg (fun xs => Binding.mk (.function u.fn xs) none u.rhs) p.joined)
      return ⟨k, u.fn, p.before, p.after, row, wrote, ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1,
        pre, tail, fun j => (left j).property, fun j => (right j).property, b, fresh, ok.2.2.2.2.2⟩
    else none
  else none

def domain (x : String) : Core.Ty 0 → List Expr → Option (Core.Ty 0)
  | .arr a r, e :: es =>
    if localName e == some x then some a else
    match Ranked.Accumulator.grouped e.val with
    | .binop y op _ =>
      if a == .nat && op.val == "+" && localName y == some x then some a else domain x r es
    | _ => domain x r es
  | _, _ => none

def constructorType (v : Subject) (k : Elaboration.Key) : Option (Core.Ty 0) :=
  (List.finRange v.names.length).findSome? fun i =>
    (List.finRange (v.group.body i).count).findSome? fun c =>
      if ({v with root := i} : Subject).key? c == some k then some (v.group.ctorTy Fin.elim0 i c) else none

def recorded (v : Subject) (ns : Namespace) (x : String) (e : ExprNode) : Option (Core.Ty 0) := do
  let ⟨(p, args), _⟩ ← Classes.Adapter.spine e
  let k ← (ns.resolve p.root.span (components p)).toOption
  let a ← constructorType v k.val <|> do
    let ⟨⟨0, body⟩, _⟩ ← ns.schemeBinding k.val | none
    return body
  domain x a args

def hint (v : Subject) (ns : Namespace) (fields : List (String × Core.Ty 0)) (x : String) : Nat → ExprNode → Option (Core.Ty 0)
  | 0, _ => none
  | n+1, e =>
    let go := fun t : Expr => hint v ns fields x n t.val
    let peer := fun u v : Expr => if localName u == some x then (localName v).bind (fun key => fields.lookup key) else none
    match e with
    | .binop u _ v => peer u v <|> peer v u <|> go u <|> go v
    | .app f y => recorded v ns x e <|> go f <|> go y
    | .ite t l r => go t <|> go l <|> go r
    | .paren v | .block v => go v
    | _ => none

abbrev Arms (bs : List (Binding Expr)) := (k : Fin bs.length) → Arm (bs.get k)
abbrev Index (v : Subject) (bs : List (Binding Expr)) :=
  (i : v.header.Index) → v.group.Tag i → Fin bs.length

def suggest (v : Subject) (ns : Namespace) (rows : Arms bs) (idx : Index v bs)
    (after : Bool) (j : Nat) : Option (Core.Ty 0) :=
  (List.finRange _).findSome? fun i =>
    (List.finRange _).findSome? fun c => do
      let u := rows (idx i c)
      let x ← binder ns (← (if after then u.pivot.after else u.pivot.before)[j]?)
      let f ← Predicate.bind? (a := {v with root := i}) (c := c) ns u.fn.val "#parent" (u.pivot.pat, u.rhs)
      let fields := List.ofFn fun k => (f.val k, v.group.args Fin.elim0 i c k)
      hint v ns fields x 256 u.rhs.val

/-- At least one right side reconstructs this sort at a known
constructor. Do not claim a predicate returning another type. -/
def reconstructs (v : Subject) (ns : Namespace) (e : Expr) : Bool :=
  match Classes.Adapter.spine e.val with
  | none => false
  | some u =>
    let k := ctorKey ns u.val.1
    k.isSome && (List.ofFn v.key?).contains k

/-- Offer the same argument hints for a non-recursive single-constructor
wrapper. The ordinary checker handles the original pattern lambda. -/
def wrapper? (P : Prepared) (ns : Namespace) (e : Expr) : Option Core.Scheme := do
  let .lambda ps rhs := e.val | none
  let q ← pivot? ns ps
  guard (!q.before.isEmpty && q.after.isEmpty)
  P.families.findSome? fun g => (Predicate.subjects g.schema).findSome? fun u => do
    let a := u.val
    guard ((List.ofFn a.key?) == [some q.key] && reconstructs a ns rhs)
    let pre ← q.before.mapM fun x => do
      let name ← binder ns x
      hint a ns [] name 256 rhs.val
    return ⟨0, Core.Ty.arrows pre.get (.arr a.self a.self)⟩

/-- Forward the first `n` arguments of a ground traversal. The
remaining argument and result become lists with a free label type. -/
def labeledType? : Nat → Core.Ty 0 → Option (Core.Ty 1)
  | 0, .arr a@(.named ..) b@(.named ..) =>
    let lift : Core.Ty 0 → Core.Ty 1 := fun t => Core.Ty.list (.prod (.param 0) (t.subst Fin.elim0))
    some (.arr (lift a) (lift b))
  | n+1, .arr a b => (labeledType? n b).map (.arr (a.subst Fin.elim0))
  | _, _ => none

/-- Propose the type of a label-preserving map of a previously
linked nominal traversal. Neither the map nor the callback is
replaced. The ordinary checker lowers both at the rigid label. -/
def labeled? (w : World) (ns : Namespace) (e : Expr) : Option Core.Scheme := do
  let .lambda ps rhs := e.val | none
  let xs ← ps.mapM (binder ns)
  let input ← xs.getLast?
  let ⟨(path, [cb, arg]), _⟩ ← Classes.Adapter.spine rhs.val | none
  let op ← (ns.resolve path.root.span (components path)).toOption
  guard (op.val == ["List", "map"] && !xs.contains path.root.val && localName arg == some input)
  let .lambda [pat] body := Ranked.Accumulator.grouped cb.val | none
  let (x, [label]) ← Traversal.childBinders ns true pat | none
  let .tuple [l, v] := Ranked.Accumulator.grouped body.val | none
  let ⟨(fn, args), _⟩ ← Classes.Adapter.spine v.val
  let names := x :: label :: xs
  guard (names.Nodup && !names.contains fn.root.val && localName l == some label)
  guard (args.mapM localName == some (xs.dropLast ++ [x]))
  let k ← (ns.resolve fn.root.span (components fn)).toOption
  let ⟨⟨0, a⟩, _⟩ ← w.lookup k.val | none
  guard (TupleShape.clear a)
  return ⟨1, ← labeledType? xs.dropLast.length a⟩

def layout? (P : Prepared) (t : Target) (s : Scope) : (d : DeclNode) → Option (Layout P t s d)
  | .value (.recursive ts bs) =>
    if active : selected t ts then do
      let rows ← all? fun k => arm? s.visible (bs.get k)
      P.families.attach.findSome? fun g => do
        let ⟨v, registered⟩ ← (Predicate.subjects g.val.schema).head?
        guard ((List.ofFn fun i => (v.group.body i).count).sum == bs.length)
        let idx ← all? fun i : v.header.Index => all? fun c : v.group.Tag i =>
          (List.finRange bs.length).find? fun k =>
            some (rows k).pivot.key == ({v with root := i} : Subject).key? c
        let first ← all? fun i : v.header.Index => (List.finRange (v.group.body i).count).head?
        guard ((List.finRange v.names.length).all fun i =>
          (List.finRange (v.group.body i).count).any fun c =>
            reconstructs {v with root := i} s.visible (rows (idx i c)).rhs)
        let row := fun i => rows (idx i (first i))
        let firstPivot := (row v.root).pivot
        let pre ← (List.range firstPivot.before.length).mapM (suggest v s.visible rows idx false)
        let post ← (List.range firstPivot.after.length).mapM (suggest v s.visible rows idx true)
        -- Use the same empty argument vector as an instantiated constructor
        -- so that the kernel can inspect the term behind requireType.
        -- Equation.output still checks equality with the declared self type.
        let result := fun i => Core.Ty.arrows post.get
          (.named (v.header.head i) Fin.elim0 (Core.nominalArgs .bool Core.Ty.param))
        [false, true].findSome? fun maps => do
          let a : Family := ⟨v, fun i => (row i).fn.val, pre, result, maps⟩
          let es : Equations a s bs post ← all? fun i : a.Id => all? fun c : a.G.Tag i =>
            equation? s post (idx i c) (rows (idx i c))
          if ok : (∀ i, TupleShape.clear (a.scheme i).body) ∧ (∀ i, (List.ofFn (a.member i).key?).Nodup) ∧
              es.positions.Perm (List.finRange bs.length) then
            return ⟨a, bs, ⟨ts, rfl, active⟩, ⟨g.val, g.property, registered⟩, ok.1, .split post es ok.2.1 ok.2.2⟩
          else none
    else none
  | _ => none

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split
