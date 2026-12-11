module

public import Silmaril.Logic.Lem.Recursion.Clauses.Source
public import Silmaril.Logic.Lem.Recursion.Ranked.Inspect
public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

/-! # Joint monomorphic inference for recursive clauses -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Clauses
open Core Elaboration
open Source (Binding name)
variable {w : World} {s : Scope}

def arrange? (s : Scope) (z h c : Binding) (pos : Position) (flip : Bool) :
    Option {m : Rows s // m.bindings = pos.arrange flip z h c} := do
  let ⟨e, he⟩ ← (rhs h).attach
  match hz : unary z, hc : unary c with
  | some (.list []), some (.cons p q) =>
    match hp : simple p, hq : simple q with
    | some (x, none), some (xs, none) =>
      if ok : name c = name z ∧ [name z, name h, x.val, xs.val].Nodup ∧
          s.visible.constructorAt [x.val] = none ∧ s.visible.constructorAt [xs.val] = none then
        return ⟨⟨z, h, c, e, x.val, xs.val, hz, he, ⟨p, q, x, xs, hc, hp, hq, rfl, rfl⟩,
          ok.1, ok.2.1, ok.2.2, pos, flip⟩, rfl⟩
      else none
    | _, _ => none
  | _, _ => none

def rows? (s : Scope) : (bs : List Binding) → Option {m : Rows s // m.bindings = bs}
  | [u, v, w] =>
    let pick := fun (x : Option {m : Rows s // m.bindings = [u, v, w]}) => x
    pick (arrange? s u v w .middle false) <|> pick (arrange? s w v u .middle true) <|>
    pick (arrange? s v u w .first false) <|> pick (arrange? s w u v .first true) <|>
    pick (arrange? s u w v .last false) <|> pick (arrange? s v w u .last true)
  | _ => none

open Pattern.Linker.Constraints

/-- One constraint problem over all written parameter and result patterns. -/
def problem {obs : @Pattern.Observations w.types}
    (R : @Pattern.Resolver w.types obs _ w.runtime 0) (ns : Namespace) (bs : List Binding) :
    Option (Shape 0) := do
  let names := (bs.map name).eraseDups
  let locals : Bindings 0 := names.zipIdx.map fun (x, i) => (x, .var i)
  let collect : Collect 0 Unit := do
    for row in bs do
      let some e := rhs row | failure
      let some t := locals.lookup (name row) | failure
      constrainMixed R ns (4 * e.span.stop.offset + 1) locals e t
  return (← collect {next := names.length}).2

/-- Share exactly one monotype per primary across all clauses. A
numeral supplies no default. Even hidden variables must be determined
before any expression is checked in the actual predecessor. -/
def propose {obs : @Pattern.Observations w.types}
    (R : @Pattern.Resolver w.types obs _ w.runtime 0) (ns : Namespace) (bs : List Binding) :
    Option (List (String × Ty 0)) := do
  let names := (bs.map name).eraseDups
  let sol ← (← problem R ns bs).solveClosed
  names.zipIdx.mapM fun (x, i) => do return (x, ← known (sol.subst i))

/-- Derive the full lambda with the group in scope. Only an exact
inverse of weakening can justify discarding these local functions. -/
def close? (go : Recur w s.visible []) (ls : List String) (Γ : Ctx 0 ls.length)
    (e : Surface.Expr) (a : Ty 0) :
    Check {u : Term w.frag Fin.elim0 a // DeclPremise.Lowered (w := w) (independent s ls Γ e u)} := do
  let v ← requireType (ps := []) e.span a (← go ls Γ e (some a))
  let some ⟨u, h⟩ := Ranked.narrow (Γ := Fin.elim0) (fun i => i.elim0) v.term
    | reject e.span "expected an independent member of the recursive group"
  return ⟨u, by unfold independent DeclPremise.Lowered Spine.Ordered.weaken; rw [h]; exact v.lowers⟩

end Silmaril.Logic.Lem.Recursion.Clauses
