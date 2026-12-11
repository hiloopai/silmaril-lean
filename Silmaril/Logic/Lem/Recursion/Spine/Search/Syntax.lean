module

public import Silmaril.Logic.Lem.Recursion.Spine.Source

/-! # Guarded list searches lacking an empty-list clause -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search
open Elaboration

def binder? (p : Surface.Pattern) : Option String := do
  let (x, none) ← simple p | none
  return x.val

def local? (e : Surface.Expr) : Option String :=
  match e.val with
  | .ident ⟨x, []⟩ => some x.val
  | _ => none

def call (e : Surface.Expr) : Option (String × String × String) := do
  let .app ⟨_, .app f x⟩ y := e.val | none
  return (← local? f, ← local? x, ← local? y)

def comparison (e : Surface.Expr) : Option (String × String) := do
  let .binop x op y := e.val | none
  guard (op.val == "=")
  return (← local? x, ← local? y)

def parameters (b : Source.Binding) : Option (String × String) := do
  let .function _ [x, y] := b.head | none
  guard b.annotation.isNone
  return (← binder? x, ← binder? y)

def fields (p : Surface.Pattern) : Option (Surface.Path × String × String × String) := do
  let .cons c rest := rowPattern p.val | none
  let .app id [k, v] := rowPattern c.val | none
  return (id, ← binder? k, ← binder? v, ← binder? rest)

def skip (p : Surface.Pattern) : Option String := do
  let .cons c rest := rowPattern p.val | none
  let .wild := rowPattern c.val | none
  binder? rest

/-- Two ordered cons rows. Both tails shadow the matched formal.
No input is specified on the empty list. -/
structure Layout (ns : Namespace) (b : Source.Binding) where
  xs : String
  query : String
  key : String
  value : String
  ctor : Surface.Path
  test : Surface.Expr
  args : parameters b = some (xs, query)
  rows : ∃ u p q branch hit miss next, b.body.val = .cases (some u) [(p, branch), (q, next)] ∧
    local? u = some xs ∧ fields p = some (ctor, key, value, xs) ∧ skip q = some xs ∧
    branch.val = .ite test hit miss ∧ local? hit = some value ∧
    call miss = some (Source.name b, xs, query) ∧ call next = some (Source.name b, xs, query)
  guardForm : comparison test = some (key, query)
  distinct : [Source.name b, xs, query, key, value, ctor.root.val, "="].Nodup
  binders : ∀ x ∈ [Source.name b, xs, query, key, value], ns.constructorAt [x] = none

def layout? (ns : Namespace) (b : Source.Binding) : Option (Layout ns b) :=
  match ha : parameters b, hb : b.body.val with
  | some (xs, y), .cases (some u) [(p, branch), (q, next)] =>
    match hf : fields p, hc : branch.val with
    | some (id, k, v, z), .ite test hit miss =>
      let f := Source.name b
      if ok : local? u = some xs ∧ z = xs ∧ skip q = some xs ∧ local? hit = some v ∧
          call miss = some (f, xs, y) ∧ call next = some (f, xs, y) ∧ comparison test = some (k, y) ∧
          [f, xs, y, k, v, id.root.val, "="].Nodup ∧ ∀ a ∈ [f, xs, y, k, v], ns.constructorAt [a] = none then
        let ⟨subject, tail, second, payload, failed, skipped, cmp, fresh, binders⟩ := ok
        some ⟨xs, y, k, v, id, test, ha,
          ⟨u, p, q, branch, hit, miss, next, hb, subject, tail ▸ hf, second, hc, payload, failed, skipped⟩,
          cmp, fresh, binders⟩
      else none
    | _, _ => none
  | _, _ => none

end Silmaril.Logic.Lem.Recursion.Spine.Search
