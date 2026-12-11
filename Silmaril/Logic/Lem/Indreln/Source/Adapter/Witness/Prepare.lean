module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Check
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Check
import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Lookup
public import Silmaril.Logic.Lem.Numeric.Source.Defs
public import Silmaril.Logic.Lem.Sugar.Sets.Head

/-! # Propose witness layouts before choosing the file compiler's type model

Variables in heads and subgoals suggest field types. Guards may
refer to later-resolved imports. Installation checks the proposal against
the complete typed rules and checks every guard in its actual scope.
-/

public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Elaboration (Key Check reject)

/-- Syntactic child candidates for a layout. A classifier for whole
conjuncts only. The typed rules independently fix the final shape. -/
def subgoals {m : Nat} (names : Fin m → String) : Nat → Surface.Expr → Check (List (Fin m × List Surface.Expr))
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

/-- Propagate expected types through saturated constructor applications.
A canonical constructor must come from this scope before we consult the
allocation table. Ordinary value applications are left to the linker. -/
private def fields (P : Datatype.Adapter.Prepared) (ns : Elaboration.Namespace) (ls : List String) :
    Nat → Core.Ty 0 → Surface.Expr → List Surface.Expr → Check (List (String × Core.Ty 0))
  | 0, _, e, _ => reject e.span "witness pattern depth exhausted"
  | n+1, a, e, xs => do
    match e.val with
    | .app f x => fields P ns ls n a f (x :: xs)
    | .paren f | .block f => fields P ns ls n a f xs
    | .cons h t =>
      let .list b := a | return []
      return (← fields P ns ls n b h []) ++ (← fields P ns ls n a t [])
    | .list ys =>
      let .list b := a | return []
      return (← ys.mapM fun y => fields P ns ls n b y []).flatten
    | .tuple (l :: r :: rest) =>
      let .prod b c := a | return []
      let tail := if rest.isEmpty then r else ⟨e.span, .tuple (r :: rest)⟩
      return (← fields P ns ls n b l []) ++ (← fields P ns ls n c tail [])
    | .ident p =>
      if ls.contains p.root.val then
        return if p.rest.isEmpty && xs.isEmpty then [(p.root.val, a)] else []
      let some key := Datatype.Adapter.ctorKey ns p | return []
      let some ⟨g, i, c⟩ := P.lookupCtor rfl key | return []
      let some inst := Datatype.Adapter.arguments? (g.law.head i) a
        | reject e.span "wrong result type for witness pattern constructor"
      let args := List.ofFn (g.focus i c inst.sizes inst.args).arg
      unless xs.length == args.length do reject e.span "wrong witness pattern constructor arity"
      return (← (xs.zip args).mapM fun (x, ty) => fields P ns ls n ty x []).flatten
    | _ => return []

private def propose {m : Nat} (P : Datatype.Adapter.Prepared) (ns : Elaboration.Namespace)
    (names : Fin m → String) (sig : Signature 0 m)
    (r : Surface.Rule) : Check (Generation.Constructor 0 m) := do
  let some i := (List.finRange m).find? fun i => names i == r.relation.val
    | reject r.relation.span "unknown relation in witness rule"
  let goals ← subgoals names 256 r.premise
  let mut hints := []
  for (j, xs) in (i, r.args) :: goals do
    unless xs.length == (sig j).arity do reject r.name.span "wrong relation arity in witness rule"
    for (x, a) in xs.zip (List.ofFn (sig j).types) do
      hints := (← fields P ns (localNames r) 256 a x []) ++ hints
  let ts ← r.binders.mapM fun (x, ann) => do
    let ty ← ann.mapM fun t => (Elaboration.lowerTypeIn ns [] 256 t).map Subtype.val
    -- Guard-only Boolean locals are supported by the finite strategy.
    -- The actual typed rule must agree on every field before installation.
    let a := (ty <|> hints.lookup x.val).getD .bool
    unless hints.all (fun (y, b) => x.val != y || a == b) do
      reject x.span "inconsistent witness field types"
    return a
  let deps := goals.map Prod.fst
  return ⟨i, ⟨ts.length, ts.get⟩, deps.length, deps.get⟩

def Layouts.groupIn (P : Datatype.Adapter.Prepared) (s : Elaboration.Scope)
    (rs : List Surface.Relation) (rules : List Surface.Rule) (span : Surface.Span) : Check Layouts := do
  let hs ← Elaboration.gather fun i => linkHeader (environment s) 256 [] (rs.get i)
  let ctors ← rules.mapM (propose P s.visible (memberNames rs) (fun i => (hs i).val))
  let names i := (rs.get i).witness.map (fun x => nullary s.path x.val)
  let some ls := register ⟨ctors.length, ctors.get⟩ names
    | reject span "uninhabited witness type"
  return ls

def Layouts.group (path : Key) (rs : List Surface.Relation) (rules : List Surface.Rule)
    (span : Surface.Span) : Check Layouts :=
  Layouts.groupIn (.empty .unit .initial []) {path, visible := .mk [] [] []} rs rules span

private def wanted (t : Surface.Target) (ts : Surface.Targets) (rs : List Surface.Relation) : Bool :=
  Elaboration.selected t ts && !(witnessNames rs).isEmpty

def Layouts.needed (t : Surface.Target) : Nat → List Surface.Decl → Bool
  | 0, _ => true
  | n+1, ds => ds.any fun d => match d.val with
    | .moduleDef _ body => Layouts.needed t n body
    | .relations ts rs _ => wanted t ts rs
    | _ => false

def Layouts.collect (t : Surface.Target) (P : Datatype.Adapter.Prepared) (s : Elaboration.Scope)
    (d : Surface.Decl) (ls : Layouts) : Check Layouts :=
  match d.val with
  | .relations ts rs rules => if wanted t ts rs then
      (Layouts.groupIn P s rs rules d.span).map (· ++ ls) else .ok ls
  | _ => .ok ls

/-- Observe only the preceding type declarations. This pass installs no
values and does not authorize any source declarations. -/
@[expose] def Layouts.prepare (t : Surface.Target) (fs : List Surface.File) : Check Layouts :=
  if fs.any (fun f => Layouts.needed t 256 f.decls) then
    let cs := Numeric.vectorHead :: Sugar.Sets.head :: Elaboration.scalarTypes
    let initial := Datatype.Source.Env.initial.external [] "vector" Numeric.Source.vectorProfile
    (Elaboration.validateInputs fs).bind fun _ => (Datatype.Adapter.initialEnv cs initial).bind fun E =>
      let start : Datatype.Adapter.Protected .unit [] :=
        ⟨.empty .unit E cs, List.nil_subset _, fun _ _ => rfl⟩
      (Datatype.Adapter.scanFiles (.observe (Layouts.collect t)) t cs fs.length (start, []) [] fs).map Prod.snd
  else .ok []

end Silmaril.Logic.Lem.Indreln.Source.Adapter
