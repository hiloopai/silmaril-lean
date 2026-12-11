module

public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Defs

/-! # Validate monomorphic rule telescopes and mapped premises

Binder types are proposals. The caller can use a printed constructor
scheme, for example. Every operand, annotation and callback is replayed.
The result is a typed group, without publishing predicates or checkers.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Mapped

open Core
open Elaboration (World Namespace Scope reject Check)
open Generation (gather)

def library (w : World) (ns : Namespace) (span : Surface.Span) : Check (Library w ns) := do
  if on : w.rules.isSome then
    let some map := Lem.Library.Lists.Mapping.map? w on | reject span "cannot certify List.map"
    let some all := Recursion.Nominal.Traversal.All.check? w on | reject span "cannot certify List.all"
    let ⟨m, hm⟩ ← ns.resolve span ["List", "map"]
    let ⟨a, ha⟩ ← ns.resolve span ["List", "all"]
    if h : m = ["List", "map"] ∧ a = ["List", "all"] then
      return ⟨map, all, h.1 ▸ hm, h.2 ▸ ha⟩
    else reject span "shadowed list traversals"
  else reject span "missing list policies"

variable {w : World} {m : Nat} {σ : Signature 0 m}
  (c : Context w [] σ) (go : Reader w c.visible)
  (ls : List String) (Γ : Ctx 0 ls.length)

def operand (t : Surface.Expr) (a : Ty 0) :
    Check {v : Term w.frag Γ a // ExpressionLinks w c.visible c.blocked (List.ofFn c.names) [] ls c.noModes Γ t.val v} := do
  let plan ← prepareTerm c ls (some go) c.blocked 256 t a
  plan.finish Γ

def readEach (e : Surface.Expr) : Check (Option (Each c ls Γ e.val)) := do
  match seen : callback e.val with
  | none => return none
  | some src =>
    let some ⟨(name, args), spineOk⟩ := spine 256 src.body | return none
    let some i := (List.finRange m).find? (fun i => c.names i == name) | return none
    if h : "List" ∉ ls ++ List.ofFn c.names ∧ c.visible.constructorAt [src.identity] = none ∧
        RowScope c src.pat then
      if hi : name = c.names i ∧ args.length = (σ i).arity ∧ args.length > 0 then
        let ⟨.list ty, _⟩ ← go [] ls Γ src.rows none | reject src.rows.span "expected list of premise inputs"
        let rows ← operand c go ls Γ src.rows ty.list
        let vs ← gather fun j : Fin (σ i).arity => do
          let t := args.get (j.cast hi.2.1.symm)
          operand c go ls Γ ⟨t.span, .lambda [src.pat] t⟩ (ty.arr ((σ i).types j))
        return some ⟨src, seen, h.1, h.2.1, h.2.2, i, args, hi.1 ▸ spineOk, hi.2.1, hi.2.2,
          ty, rows.val, rows.property, fun j => (vs j).val, fun j => (vs j).property⟩
      else reject src.body.span "unsaturated mapped premise"
    else reject e.span "invalid pattern or shadowed predicate or traversal in mapped premise"

def leaf (e : Surface.Expr) : Check (Body c ls Γ e.val) := do
  if let some u ← readEach c go ls Γ e then return .each u
  let plan ← prepareLeaf c ls (some go) 256 e
  let p ← plan.finish Γ
  return .ordinary p.val p.property

def readBody : Nat → (e : Surface.Expr) → Check (Body c ls Γ e.val)
  | 0, e => reject e.span "mapped premise depth exhausted"
  | n+1, ⟨span, node⟩ =>
    match node with
    | .paren a => Body.paren <$> readBody n a
    | .block a => Body.block <$> readBody n a
    | .binop a op b =>
      if h : op.val = "&&" then do
        let some ⟨law⟩ := conjunction? w c.visible | reject op.span "shadowed conjunction"
        return .both h law (← readBody n a) (← readBody n b)
      else leaf c go ls Γ ⟨span, .binop a op b⟩
    | u => leaf c go ls Γ ⟨span, u⟩

def readClause (types : Types) (r : Surface.Rule) (hints : List (Ty 0)) :
    Check (Clause c types r) := do
  let names := localNames r
  if ok : LocalScope c names ∧ names.length = hints.length then
    let ctx := fun j : Fin names.length => hints.get (j.cast ok.2)
    let ann ← gather fun j => do
      let plan ← prepareAnnotation (w := w) (ps := []) names types 256 j (annotation r j)
      plan.finish ctx
    let a ← prepareAtom c names (some go) 256 r.relation.span r.relation.val r.args
    let hv ← a.finish ctx
    let body ← readBody c go names ctx 256 r.premise
    return ⟨ctx, ok.1, fun j => (ann j).down, body, hv.val, hv.property⟩
  else reject r.name.span "invalid mapped rule binders or telescope length"

def check (E : Environment) (w : World) (s : Scope) (go : Surface.Rule → Reader w s.visible) (span : Surface.Span)
    (rs : List Surface.Relation) (rules : List Surface.Rule) (hints : Surface.Rule → Check (List (Ty 0))) :
    Check (Group E w s rs rules) := do
  if no : ∀ i : Fin rs.length, (rs.get i).functions.length = 0 then
    let lib ← library w s.visible span
    let hs ← gather fun i => linkHeader E 256 [] (rs.get i)
    let sig := fun i => (hs i).val
    let ctx := context E w s rs [] sig
    let cs ← gather fun k => do
      let r := rules.get k
      readClause ctx (go r) E.types r (← hints r)
    if wf : WellFormed (memberNames rs) (List.ofFn fun k => (cs k).direct) then
      let b : Block w.frag sig := ⟨_, _, wf⟩
      if ok : Fresh E w s rs b ∧ Dependencies rs b then
        return ⟨sig, fun i => (hs i).property, no, lib, cs, wf, ok.1, ok.2⟩
      else reject span "conflicting name or missing witness dependency"
    else reject span "ill-formed mapped relation group"
  else reject span "cannot synthesize search for mapped premises"

end Silmaril.Logic.Lem.Indreln.Source.Mapped
