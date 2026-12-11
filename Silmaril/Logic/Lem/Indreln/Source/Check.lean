module

public import Silmaril.Logic.Lem.Indreln.Source.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Rule.Check

/-! # Elaborate an active Surface relations declaration -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source

open Core
open Elaboration (Scope World Check reject)
open Generation (gather)

def domains {n : Nat} : Ty n → List (Ty n)
  | .arr a b => a :: domains b
  | _ => []

def linkHeader (E : Environment) (fuel : Nat) (ps : List String) (r : Surface.Relation) :
    Check {t // Header E ps r t} := do
  if hp : Elaboration.parameters r.scheme.quant = some ps then
    let ⟨a, ha⟩ ← E.types.lower ps fuel r.scheme.body
    let xs := domains a
    let t : Telescope ps.length := ⟨xs.length, xs.get⟩
    if h : a = Binders.predTy t.types then return ⟨t, hp, h ▸ ha⟩
    else reject r.name.span "relation must return bool"
  else reject r.name.span "group must share one unconstrained type parameter list"

def linkGroup (E : Environment) (w : World) (s : Scope) (fuel : Nat) (span : Surface.Span)
    (rs : List Surface.Relation) (rules : List Surface.Rule) (go? : Option (Reader w s.visible) := none) :
    Check (Linked E w s rs rules) := do
  let some r := rs.head? | reject span "empty relation group"
  let some ps := Elaboration.parameters r.scheme.quant
    | reject r.name.span "unsupported type parameters"
  if nd : ps.Nodup then
    let hs ← gather fun i => linkHeader E fuel ps (rs.get i)
    let σ := fun i => (hs i).val
    let c := context E w s rs ps σ
    let vs ← gather fun k => linkRule c E.types fuel (rules.get k) go?
    let cs := fun k => (vs k).val
    if wf : WellFormed (memberNames rs) (List.ofFn cs) then
      let B : Block w.frag σ := ⟨memberNames rs, List.ofFn cs, wf⟩
      if fresh : Fresh E w s rs B then
        if deps : Dependencies rs B then
          let modes ← gather fun i => gather fun j : Functions rs i =>
            readMode ((rs.get i).witness.map (·.val)) (σ i).arity ((rs.get i).functions.get j).2
          return ⟨ps, nd, σ, fun i => (hs i).property, cs, fun k => (vs k).property, wf,
            fresh, deps, modes⟩
        else reject span "missing witness or checker for a dependency"
      else reject span "name collision, conflicting specification or polymorphic generation"
    else reject span "duplicate relation or label, or member without rules"
  else reject r.name.span "duplicate type parameter"

/-- Hook for the file compiler. Delegate inactive declarations to its
existing target and shadowing policy. -/
def linkDecl (E : Environment) (w : World) (s : Scope) (target : Surface.Target)
    (d : Surface.Decl) (fuel := 256) (go? : Option (Reader w s.visible) := none) :
    Check (Export E w s target d) :=
  match hd : d.val with
  | .relations ts rs rules =>
    if h : Elaboration.selected target ts = true then do
      let b ← linkGroup E w s fuel d.span rs rules go?
      return ⟨ts, rs, rules, hd, h, b⟩
    else reject d.span "inactive relation declaration"
  | _ => reject d.span "expected indreln"

end Silmaril.Logic.Lem.Indreln.Source
