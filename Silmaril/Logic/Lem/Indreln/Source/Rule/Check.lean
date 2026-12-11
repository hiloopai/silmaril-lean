module

public import Silmaril.Logic.Lem.Indreln.Source.Rule.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Expression.Thms
public import Silmaril.Logic.Lem.Indreln.Generation.Search.Defs

/-! # Infer the universally bound locals jointly, then replay each expression -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source

open Core
open Elaboration (Check World reject)
open Generation (gather)

variable {w : World} {ps : List String} {m : Nat} {σ : Signature ps.length m}

def spine : Nat → (e : Surface.Expr) → Option {v : String × List Surface.Expr // Spine e.val v.1 v.2}
  | 0, _ => none
  | k+1, ⟨_, e⟩ =>
    match e with
    | .ident p => if h : p.rest = [] then some ⟨(p.root.val, []), .ident h⟩ else none
    | .app f x => do
      let ⟨v, h⟩ ← spine k f
      return ⟨(v.1, v.2 ++ [x]), .app h⟩
    | .paren a => do
      let ⟨v, h⟩ ← spine k a
      return ⟨v, .paren h⟩
    | .block a => do
      let ⟨v, h⟩ ← spine k a
      return ⟨v, .block h⟩
    | _ => none

abbrev Obligation (F : Fragment) (n d : Nat) := Inference.Expr F d × Ty n

/-- Local variables occupy the first d indices. Each expression allocates
its own fresh variables above the previous high-water mark. -/
def constraints {F : Fragment} {n d : Nat} (start : Nat) :
    List (Obligation F n d) → Inference.Equations (@Inference.Head.arity n)
  | [] => []
  | (e, a) :: rest =>
    let g := Inference.generate (fun i => .var i.val) start e
    g.problem (some a) ++ constraints g.next rest

def inferLocals {F : Fragment} {n d : Nat} (span : Surface.Span) (os : List (Obligation F n d)) :
    Check (Ctx n d) :=
  match Inference.solve (constraints d os) with
  | none => reject span "inconsistent rule types"
  | some μ =>
    if ∀ i : Fin d, (μ i.val).vars = [] then
      .ok fun i => Inference.Pattern.decode Ty.param (fun _ => .bool) (μ i.val)
    else reject span "ambiguous quantified variable"

structure Prepared (F : Fragment) {n d : Nat} (α : Ctx n d → Type) where
  obligations : List (Obligation F n d)
  finish : (Γ : Ctx n d) → Check (α Γ)

def Prepared.map {F : Fragment} {n d : Nat} {α β : Ctx n d → Type}
    (a : Prepared F α) (f : ∀ Γ, α Γ → β Γ) : Prepared F β :=
  ⟨a.obligations, fun Γ => (a.finish Γ).map (f Γ)⟩

variable (c : Context w ps σ) (ls : List String)

abbrev AtomPlan (s : String) (xs : List Surface.Expr) :=
  Prepared w.frag fun Γ => {a // AtomLinks c ls Γ s xs a}

def prepareAtom (k : Nat) (span : Surface.Span) (s : String) (xs : List Surface.Expr) :
    Check (AtomPlan c ls s xs) := do
  let some i := (List.finRange m).find? (fun i => c.names i == s)
    | reject span "conclusion is not a member of this group"
  if hi : s = c.names i then
    if h : xs.length = (σ i).arity then
      let arg := fun j : Fin (σ i).arity => xs.get (j.cast h.symm)
      let ds ← gather fun j => resolve w c.visible c.blocked (List.ofFn c.names) ls k (arg j)
      return ⟨List.ofFn fun j => ((ds j).expr, (σ i).types j), fun Γ => do
        let ts ← gather fun j => (ds j).check Γ (arg j).span ((σ i).types j)
        return ⟨⟨i, fun j => (ts j).val⟩, hi, h, fun j => (ts j).property⟩⟩
    else reject span "relation argument count does not match declaration"
  else reject span "unknown relation"

abbrev PremisePlan (e : Surface.ExprNode) :=
  Prepared w.frag fun Γ => {p // PremiseLinks c ls Γ e p}

def prepareLeaf (k : Nat) (e : Surface.Expr) : Check (PremisePlan c ls e.val) := do
  if let some ⟨(s, xs), hs⟩ := spine k e then
    if s ∈ List.ofFn c.names then
      let a ← prepareAtom c ls k e.span s xs
      return a.map fun _ v => ⟨.call v.val, .call hs v.property⟩
  let t ← resolve w c.visible c.guardBlocked (List.ofFn c.names) ls k e
  return ⟨[(t.expr, .bool)], fun Γ => do
    let v ← t.check Γ e.span .bool
    return ⟨.test v.val, .test v.property⟩⟩

def conjunction? (w : World) (ns : Elaboration.Namespace) : Option (PLift (Conjunction w ns)) :=
  if empty : ns.values.lookup "&&" = none then some ⟨.syntax empty⟩
  else if key : ns.values.lookup "&&" = some ["Bool", "&&"] then
    match found : w.lookup ["Bool", "&&"] with
    | none => none
    | some ⟨s, f⟩ =>
      if h : s = ⟨0, .arr .bool (.arr .bool .bool)⟩ then
        let g := h ▸ f
        let op : Bool → Bool → Bool := w.runtime ⟨0, .arr .bool (.arr .bool .bool)⟩ g Fin.elim0
        if ok : ∀ a b, op a b = (a && b) then
          some ⟨.imported g key (by cases h; exact found) ok⟩
        else none
      else none
  else none

def preparePremise : Nat → (e : Surface.Expr) → Check (PremisePlan c ls e.val)
  | 0, e => reject e.span "premise depth exhausted"
  | k+1, ⟨span, node⟩ =>
    match node with
    | .paren e => do
      let a ← preparePremise k e
      return a.map fun _ v => ⟨v.val, .paren v.property⟩
    | .block e => do
      let a ← preparePremise k e
      return a.map fun _ v => ⟨v.val, .block v.property⟩
    | .binop l op r =>
      if ho : op.val = "&&" then
        if let some ⟨hv⟩ := conjunction? w c.visible then do
          let a ← preparePremise k l
          let b ← preparePremise k r
          return ⟨a.obligations ++ b.obligations, fun Γ => do
            let p ← a.finish Γ
            let q ← b.finish Γ
            return ⟨.both p.val q.val, .both ho hv p.property q.property⟩⟩
        else reject op.span "shadowed conjunction"
      else prepareLeaf c ls (k+1) ⟨span, .binop l op r⟩
    | other => prepareLeaf c ls (k+1) ⟨span, other⟩

def prepareAnnotation (types : Types) (k : Nat) (i : Fin ls.length) (opt : Option Surface.Ty) :
    Check (Prepared w.frag fun Γ : Ctx ps.length ls.length =>
      PLift (∀ t, opt = some t → types.forms ps t.val (Γ i))) :=
  match opt with
  | none => .ok ⟨[], fun _ => .ok ⟨fun _ h => nomatch h⟩⟩
  | some t => do
    let ⟨a, ha⟩ ← types.lower ps k t
    return ⟨[(.var i, a)], fun Γ =>
      if h : a = Γ i then .ok ⟨fun _ he => Option.some.inj he ▸ h ▸ ha⟩
      else reject t.span "inconsistent local annotation"⟩

def linkRule (types : Types) (fuel : Nat) (r : Surface.Rule) :
    Check {v // RuleLinks c types r v} := do
  let ls := localNames r
  if scope : LocalScope c ls then
    let ann ← gather fun i => prepareAnnotation (w := w) (ps := ps) ls types fuel i (annotation r i)
    let a ← prepareAtom c ls fuel r.relation.span r.relation.val r.args
    let p ← preparePremise c ls fuel r.premise
    let Γ ← inferLocals r.name.span
      ((List.ofFn fun i => (ann i).obligations).flatten ++ a.obligations ++ p.obligations)
    let hs ← gather fun i => (ann i).finish Γ
    let av ← a.finish Γ
    let pv ← p.finish Γ
    return ⟨⟨r.name.val, ⟨_, Γ⟩, pv.val, av.val⟩,
      .mk Γ scope (fun i => (hs i).down) pv.property av.property⟩
  else reject r.name.span "duplicate or shadowing rule variable"

end Silmaril.Logic.Lem.Indreln.Source
