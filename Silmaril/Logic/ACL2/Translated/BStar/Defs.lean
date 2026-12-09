module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

/-!
A conservative source fragment of `b*` with sequential simple binders and `(when test)` early
returns, and its elaboration into translated terms.

The fragment and its meaning are defined here; they are not derived from, or checked against,
ACL2's `b*` macro expansion. Leaf expressions are already translated terms. A simple binder
`(x value)` becomes a closed translated lambda that binds `x` and passes every other variable in
scope through. A binder `((when test) result)` becomes an IF whose non-NIL arm is `result`.
Guards, `define`, read-time evaluation, other binder kinds, and ACL2 admission are not modeled.
-/

namespace Silmaril.Logic.ACL2.Translated.BStar

open Standard

/-- One binder of the fragment. -/
inductive Binder where
  /-- `(name value)`: evaluate `value` and bind it to `name` for the rest of the form. -/
  | bind (name : Name) (value : Raw)
  /-- `((when test) result)`: return `result` if `test` is non-NIL, otherwise continue. -/
  | when (test result : Raw)

/-- `(b* (binder ...) body)` with a single body form. -/
structure Form where
  binders : List Binder
  body : Raw

/-- The scope after binding `name`: `name` first, then the other names in their order. -/
def extend (name : Name) (scope : List Name) : List Name := name :: scope.filter (· ≠ name)

/-- Variable actuals in order. -/
def varArgs : List Name → RawArgs
  | [] => .nil
  | name :: names => .cons (.var name) (varArgs names)

/-- Elaborate the binders in a lexical scope. -/
def elaborate (scope : List Name) : List Binder → Raw → Raw
  | [], body => body
  | .bind name value :: rest, body =>
      .lambda (extend name scope) (elaborate (extend name scope) rest body)
        (.cons value (varArgs (scope.filter (· ≠ name))))
  | .when test result :: rest, body => .ite test result (elaborate scope rest body)

def Form.elaborate (scope : List Name) (form : Form) : Raw := BStar.elaborate scope form.binders form.body

/-- A named environment read through a lexical scope. -/
def named (env : Name → Object) (scope : List Name) : Fin scope.length → Object :=
  fun i => env (scope.get i)

/-- Every leaf expression lowers in the scope where it occurs. -/
def wellScoped (S : Signature) (scope : List Name) : List Binder → Raw → Bool
  | [], body => (lower S scope body).isSome
  | .bind name value :: rest, body =>
      (lower S scope value).isSome && wellScoped S (extend name scope) rest body
  | .when test result :: rest, body =>
      (lower S scope test).isSome && (lower S scope result).isSome && wellScoped S scope rest body

/-- The fragment's meaning over a named environment, without elaboration. Leaves are evaluated
by lowering them in their own scope; `none` exactly when some leaf does not lower. -/
def eval? {S : Signature} (M : Interpretation S) (scope : List Name) (env : Name → Object) :
    List Binder → Raw → Option Object
  | [], body => (lower S scope body).map (·.eval M (named env scope))
  | .bind name value :: rest, body => do
      let checked ← lower S scope value
      eval? M (extend name scope)
        (fun other => if other = name then checked.eval M (named env scope) else env other) rest body
  | .when test result :: rest, body => do
      let test ← lower S scope test
      let result ← lower S scope result
      let rest ← eval? M scope env rest body
      return if test.eval M (named env scope) = Object.nil then rest
        else result.eval M (named env scope)

end Silmaril.Logic.ACL2.Translated.BStar
