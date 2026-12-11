module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Check
public import Silmaril.Logic.Lem.Elaboration.File.Defs

/-! # Propose witness layouts before choosing the file compiler's type model

Variables in heads and subgoals suggest field types. Guards may
refer to later-resolved imports. Installation checks the proposal against
the complete typed rules and checks every guard in its actual scope.
-/

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Elaboration (Key Check reject)

private def subgoals {m : Nat} (names : Fin m → String) : Nat → Surface.Expr → Check (List (Fin m × List Surface.Expr))
  | 0, e => reject e.span "witness premise depth exhausted"
  | fuel+1, e =>
    match e.val with
    | .paren a | .block a => subgoals names fuel a
    | .binop a op b => do
      if op.val != "&&" then return []
      return (← subgoals names fuel a) ++ (← subgoals names fuel b)
    | _ =>
      let member := (spine (fuel+1) e).bind fun v =>
        ((List.finRange m).find? fun i => names i == v.val.1).map fun i => (i, v.val.2)
      .ok member.toList

private def propose {m : Nat} (names : Fin m → String) (sig : Signature 0 m)
    (r : Surface.Rule) : Check (Generation.Constructor 0 m) := do
  let some i := (List.finRange m).find? fun i => names i == r.relation.val
    | reject r.relation.span "unknown relation in witness rule"
  let goals ← subgoals names 256 r.premise
  let args := ((i, r.args) :: goals).flatMap fun (j, xs) => xs.zip (List.ofFn (sig j).types)
  let ts := r.binders.map fun (x, _) =>
    let pat := args.find? fun (arg, _) =>
      (spine 256 arg).any fun a => a.val.1 == x.val && a.val.2.isEmpty
    -- The finite strategy may also bind Boolean locals absent from every pattern.
    (pat.map Prod.snd).getD .bool
  let deps := goals.map Prod.fst
  return ⟨i, ⟨ts.length, ts.get⟩, deps.length, deps.get⟩

def Layouts.group (path : Key) (rs : List Surface.Relation) (rules : List Surface.Rule)
    (span : Surface.Span) : Check Layouts := do
  let hs ← Elaboration.gather fun i => linkHeader {} 256 [] (rs.get i)
  let ctors ← rules.mapM (propose (memberNames rs) (fun i => (hs i).val))
  let names i := (rs.get i).witness.map (fun x => nullary path x.val)
  let some ls := register ⟨ctors.length, ctors.get⟩ names
    | reject span "uninhabited witness type"
  return ls

private def declarations (t : Surface.Target) : Nat → Key → List Surface.Decl → Check Layouts
  | 0, _, _ => reject default "witness module depth exhausted"
  | fuel+1, path, ds => do
    let mut ls := []
    for d in ds do
      match d.val with
      | .moduleDef x body => ls := (← declarations t fuel (path ++ [x.val]) body) ++ ls
      | .relations ts rs rules =>
        if Elaboration.selected t ts && !(witnessNames rs).isEmpty then
          ls := (← Layouts.group path rs rules d.span) ++ ls
      | _ => pure ()
    return ls

/-- Propose carriers for monomorphic structural arguments. This pass
creates no symbols and accepts no declarations on behalf of the linker. -/
def Layouts.prepare (t : Surface.Target) (fs : List Surface.File) : Check Layouts := do
  let mut ls := []
  for f in fs do
    let some name := Elaboration.moduleName f | reject default "invalid witness module filename"
    ls := (← declarations t 256 [name] f.decls) ++ ls
  return ls

end Silmaril.Logic.Lem.Indreln.Source.Adapter
