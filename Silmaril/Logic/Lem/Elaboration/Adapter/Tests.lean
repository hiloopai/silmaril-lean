module

public import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Exercise the common adapter interface with two small independent rules

The test policy admits only a nullary, singleton variant realized on Unit,
and exhaustive Boolean cases in true/false order.
-/

namespace Silmaril.Logic.Lem.Elaboration.AdapterTests
open Core

private def singleton : Surface.DeclNode → Option (String × String)
  | .types [⟨t, [], none, .variant [(c, [])]⟩] => some (t.val, c.val)
  | _ => none

private def ctor (s : Scope) (t : String) : TypeCtor := ⟨s.path, t, 0, 0⟩

private def publication (s : Scope) (t c : String) : Publication :=
  {types := [ctor s t], values := [c], constructors := [c]}

private def scheme (s : Scope) (t : String) : Scheme :=
  ⟨0, .named (ctor s t) Fin.elim0 Fin.elim0⟩

private def variants : Rules where
  target := .hol
  declaration _ s d p v := ∃ t c, singleton d.val = some (t, c) ∧
    p = publication s t c ∧ v.types = TypeModel.unit ∧
    ∃ a : v.frag.Const (scheme s t), v.lookup (s.key c) = some ⟨_, a⟩ ∧
      ∀ δ, v.runtime _ a δ = (@Ty.denote _ v.types δ (scheme s t).body).point

private def branches : Surface.ExprNode → Option Surface.ExprNode
  | .cases (some x) [(⟨_, .lit (.bool true)⟩, y), (⟨_, .lit (.bool false)⟩, z)] =>
    some (.ite x y z)
  | _ => none

private def booleans : Rules where
  target := .hol
  step _ _ _ ls Γ e a t cs :=
    ∃ body, branches e = some body ∧ cs = [⟨ls, Γ, body, a, t⟩]

private def policy := variants.union booleans rfl

private def pointModel [TypeModel] (s : Scheme) : Model (single s)
  | _, .fresh, δ => (s.body.denote δ).point

private def primitive (w : World) (k : Key) (s : Scheme) (h : w.lookup k = none) :
    Primitives w where
  frag := single s
  names x := if x = k then some ⟨s, .fresh⟩ else none
  fresh x c hc := by by_cases eq : x = k <;> simp_all
  unique x y c hx hy := by simp at hx hy; exact hx.1.trans hy.1.symm
  reference := @pointModel w.types s
  implementation := @pointModel w.types s
  correct := rfl
  abstractModel := fun [_] => pointModel s

private def typeHook : Hooks (some policy) TypeModel.unit where
  plan _ s d := (singleton d.val).map fun (t, c) => .ok (publication s t c)
  install w hr hd s d p _ :=
    match shape : singleton d.val with
    | none => none
    | some (t, c) => some <| do
      if hp : p = publication s t c then
        if fresh : w.lookup (s.key c) = none then
          let a := primitive w (s.key c) (scheme s t) fresh
          let e := Extension.install w a (by simp [hr])
          return ⟨_, e, policy, hr, .inl ⟨t, c, shape, hp, hd, .inr .fresh,
            by simp [World.frame, World.install, a, primitive, Entry.map, Hom.right],
            fun _ => rfl⟩⟩
        else reject d.span "duplicate constructor"
      else reject d.span "incorrect singleton publication"

private def caseHook : Hooks (some policy) TypeModel.unit where
  expression w hr _ ns ps go ls Γ e hint :=
    match shape : branches e.val with
    | none => none
    | some body => some <| do
      let ⟨a, b⟩ ← go ls Γ ⟨e.span, body⟩ hint
      let c := b.premise
      let v := Checked.adaptStep (ns := ns) (ps := ps) (e := e.val)
        b.term [c] hr (.inr ⟨body, shape, rfl⟩) (by simpa [c, Checked.premise] using b.lowers)
      return ⟨a, v⟩

private def hooks := typeHook.orElse caseHook

/-- Used by the pinned source replay. -/
public def evaluate (ss : Sources) : Check (List (Key × Bool)) :=
  (linkSourcesWith policy TypeModel.unit hooks ss).map fun d =>
    d.development.claims.map fun c => (c.key, c.run)

private def base := ("base.lem", "module N = struct type t = | Tag end
  let id x = x assert ok : id true")

private def use := ("use.lem", "import Base module Q = Base.N open Q
  val k : Q.t -> bool let k v = true
  let v = Base.id Tag
  assert a : k v
  assert b : Base.id (match k Q.Tag with true -> false | false -> true end)")

private def expected : List (Key × Bool) :=
  [(["Base", "ok"], true), (["Use", "a"], true), (["Use", "b"], false)]

#guard (evaluate [use, base]).toOption == some expected

-- Continue the same file chain without the declaration installer.
private def continuation : Bool := Id.run do
  let .ok seed := linkSourcesWith policy TypeModel.unit typeHook [base] | return false
  let .ok fs := parseSources [use] | return false
  let .ok b := linkAfter caseHook seed.development fs | return false
  let names := publicNames b.exports
  return b.claims.map (fun c => (c.key, c.run)) == expected &&
    names.constructorAt ["Use", "Q", "Tag"] == some ["Base", "N", "Tag"] &&
    (names.constructorAt ["Use", "Tag"]).isNone &&
    !(linkAfter hooks seed.development seed.inputs).isOk

#guard continuation

private def fails (s why : String) (h := hooks) : Bool :=
  match linkSourcesWith policy TypeModel.unit h [("test.lem", s)] with
  | .ok _ => false
  | .error e => e.message.contains why

#guard fails "val Tag : bool type t = | Tag" "declared signature"
#guard fails "type t = | Tag type t = | Other" "publication"
#guard fails "type t = | Tag type u = | Tag" "publication"
#guard fails "type bool = | Tag" "publication"
#guard fails "type t = | Tag" "no typed installer" {plan := typeHook.plan}
#guard fails "type t = | Tag val f : t bool let f = Tag" "arity"
#guard fails "type t = | Tag type u = | Other val x : t let x = Other" "type mismatch"
#guard fails "type t = | Tag val f : t -> bool let f Tag = true" "constructor parameter"
#guard fails "type t = | Tag assert x : let Tag = true in Tag" "constructor binding"
#guard fails "assert x : match true with true -> true end" "pattern match"
#guard fails "type t = | Tag assert x : match Tag with true -> true | false -> true end" "type mismatch"
#guard fails "let rec f x = x" "recursive"

private def refuse : Hooks (some policy) TypeModel.unit where
  plan _ _ d := some (reject d.span "refused")
  expression _ _ _ _ _ _ _ _ e _ := some (reject e.span "refused expression")

#guard fails "type t = | Tag" "refused" (refuse.orElse typeHook)
#guard fails "assert x : true" "refused expression" (refuse.orElse caseHook)
#guard (linkSourcesWith policy TypeModel.unit refuse
  [("test.lem", "let {ocaml} x = true assert {ocaml} y : x")]).isOk

-- A policy can reserve overlapping forms under joint inference. The
-- inner identifier must then reach the hook with the surrounding scope.
private def guardedRules : Rules where
  target := .hol
  reserved _ node := match node with
    | .ident p => p.root.val == "protected"
    | _ => false

private def guarded : Hooks (some guardedRules) TypeModel.unit where
  expression _ _ _ ns _ _ _ _ e _ :=
    if guardedRules.reserved ns e.val then some (reject e.span "reserved name") else none

#guard match linkSourcesWith guardedRules TypeModel.unit guarded
    [("test.lem", "let id x = x let protected = true assert p : id protected")] with
  | .ok _ => false
  | .error e => e.message == "reserved name"

end Silmaril.Logic.Lem.Elaboration.AdapterTests
