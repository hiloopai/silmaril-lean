module

public import Silmaril.Logic.Lem.Datatype.Indexed.Thms
public import Silmaril.Logic.Lem.Datatype.Source.Check

/-! # Checking simultaneous source declarations at each member's own profile -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed
open Core Source
open Elaboration (Check Key reject)
variable {H : Header} {heads : H.Index → TypeCtor} {p : TypeCtor}

abbrev Labeled (heads : H.Index → TypeCtor) (p : TypeCtor) :=
  Σ s : Field H, Label heads p s

abbrev Prior := (c : TypeCtor) → Option {w : Positive.Wrapper // w.head = c}

def Prior.Realizes (prior : Prior) (D : TypeModel) :=
  ∀ c w, prior c = some w → w.val.Realizes D

abbrev Prior.Supports {s : Field H} (prior : Prior) (a : Label heads p s) :=
  ∀ D, prior.Realizes D → a.Ready D

theorem unaryArgs {n} {A : Type} (one : n = 1) (ts : Fin n → A) (i : Fin n) :
    (fun _ => ts i) = ts := by
  subst n; exact funext fun j => congrArg ts (Subsingleton.elim i j)

abbrev Classified (prior : Prior) (heads : H.Index → TypeCtor) (p : TypeCtor)
    (t : Template p.arity p.numArity) :=
  {f : Labeled heads p // f.2.template = t ∧ prior.Supports f.2}

/-- Classification accounts for the entire expanded type. Recursive
arguments of a *current* head must themselves be external. -/
def classifyUsing (prior : Prior) (heads : H.Index → TypeCtor) (p : TypeCtor)
    (t : Template p.arity p.numArity) : Option (Classified prior heads p t) :=
  if old : t.Uses H.old then some ⟨⟨_, .atom ⟨t, old⟩⟩, rfl, fun _ _ => trivial⟩
  else match t with
  | .named c ws ts =>
    if c ∈ H.old then do
      let ⟨⟨w, eq⟩, e⟩ ← (prior c).attach
      if safe : w.head :: w.header.old ⊆ H.old then
        let i : Fin c.arity := ⟨0, by rw [← eq, show w.head.arity = 1 from w.unary]; decide⟩
        let ⟨x, hx, rx⟩ ← classifyUsing prior heads p (ts i)
        return (by
          subst c
          refine ⟨⟨_, .wrap w safe ws x.2⟩, ?_, fun D h => ⟨h _ _ e, rx D h⟩⟩
          exact congrArg (Numeric.Ty.named w.head ws)
            ((congrArg (fun u _ => u) hx).trans (unaryArgs w.unary ts i)))
      else none
    else (List.finRange _).findSome? fun i =>
      if e : c = heads i then by
        subst c
        exact if ok : ∀ j, Template.Uses H.old (ts j) then
          some ⟨⟨_, .child i ws (fun j => ⟨ts j, ok j⟩)⟩, rfl, fun _ _ => trivial⟩ else none
      else none
  | .arr a b => do
    let ⟨d, hd⟩ ← Input.read? a
    let ⟨x, hx, rx⟩ ← classifyUsing prior heads p b
    return ⟨⟨_, .power d x.2⟩, congrArg₂ Numeric.Ty.arr hd hx, rx⟩
  | .prod a b => do
    let ⟨x, hx, rx⟩ ← classifyUsing prior heads p a
    let ⟨y, hy, ry⟩ ← classifyUsing prior heads p b
    return ⟨⟨_, .prod x.2 y.2⟩, congrArg₂ Numeric.Ty.prod hx hy, fun D h => ⟨rx D h, ry D h⟩⟩
  | .list a => do
    let ⟨x, hx, rx⟩ ← classifyUsing prior heads p a
    return ⟨⟨_, .list x.2⟩, congrArg Numeric.Ty.list hx, rx⟩
  | _ => none
termination_by structural t

def classify (heads : H.Index → TypeCtor) (p : TypeCtor) (t : Template p.arity p.numArity) :
    Option {f : Labeled heads p // f.2.template = t} :=
  (classifyUsing (fun _ => none) heads p t).map fun x => ⟨x.1, x.2.1⟩

/-- The ordinary header supplies the exact member names, indices and external
heads. Arity now comes from each original declaration. -/
abbrev head {path ds scope} (i : (header path ds scope).Index) :=
  (profile (original i).params).head path (original i).name.val

structure Branches (heads : H.Index → TypeCtor) (p : TypeCtor) where
  body : Body H
  slot : (c : Fin body.count) → (j : Fin (body.layout c).arity) → Label heads p ((body.layout c).field j)

def record (xs : List (Surface.Name × Surface.Ty)) (fs : Fin (names xs).length → Labeled heads p) :
    Branches heads p :=
  ⟨.record (names xs) (fun j => (fs j).1), fun _ j => (fs j).2⟩

def variant (xs : List (Surface.Name × List Surface.Ty))
    (fs : (c : Fin (names xs).length) → Fin (atName xs c).length → Labeled heads p) : Branches heads p :=
  ⟨.variant (names xs) (fun c => ⟨_, fun j => (fs c j).1⟩), fun c j => (fs c j).2⟩

/-- In particular no constructor, field or type argument can be dropped or reordered. -/
inductive BodyOf (E : Env) (q : Profile) (path : Key) (name : String) :
    Surface.TypeBody → Branches heads (q.head path name) → Prop where
  | record {xs fs} : (∀ j, Forms E q (atName xs j).val (.ty (fs j).2.template)) →
      BodyOf E q path name (.record xs) (record xs fs)
  | variant {xs fs} : (∀ c j, Forms E q ((atName xs c).get j).val (.ty (fs c j).2.template)) →
      BodyOf E q path name (.variant xs) (variant xs fs)

structure Batch (path : Key) (E : Env) (ds : List Surface.TypeDef) where
  scope : Env
  declared : DeclaresAll path E ds scope
  branches : (i : (header path ds scope).Index) → Branches head (head i)
  bodies : ∀ i, BodyOf scope (profile (original i).params) path (original i).name.val
    (original i).body (branches i)
  checked : (Labels.mk (G := ⟨fun i => (branches i).body⟩) (fun i => (branches i).slot)).Checked

namespace Batch
variable {path E ds} (b : Batch path E ds)

def group : Group (header path ds b.scope) := ⟨fun i => (b.branches i).body⟩

def labels : Labels b.group head := ⟨fun i => (b.branches i).slot⟩

def env : Env := {b.scope with heads := List.ofFn (head (path := path) (ds := ds) (scope := b.scope)) ++ b.scope.heads}

end Batch

def lowerField (prior : Prior) (E : Env) (heads : H.Index → TypeCtor) (q : Profile) (path : Key) (name : String)
    (x : Surface.Ty) : Check {f : Labeled heads (q.head path name) // Forms E q x.val (.ty f.2.template) ∧ prior.Supports f.2} := do
  let ⟨t, ht⟩ ← lowerType E q x
  let some ⟨f, hf, r⟩ := classifyUsing prior heads (q.head path name) t
    | reject x.span (FullSet.diagnostic (.named (q.head path name) Adapter.anchor Ty.param)
        (t.erase Adapter.anchor))
  return ⟨f, hf.symm ▸ ht, r⟩

def body (prior : Prior) (E : Env) (heads : H.Index → TypeCtor) (path : Key) (d : Surface.TypeDef) :
    Check {b : Branches heads ((profile d.params).head path d.name.val) //
      BodyOf E (profile d.params) path d.name.val d.body b ∧ ∀ c j, prior.Supports (b.slot c j)} := do
  let field := lowerField prior E heads (profile d.params) path d.name.val
  match e : d.body with
  | .record xs =>
    let fs ← collect fun j => field (atName xs j)
    return ⟨record xs (fun j => (fs j).val), e.symm ▸ BodyOf.record (fun j => (fs j).property.1),
      fun _ j => (fs j).property.2⟩
  | .variant xs =>
    let fs ← collect fun c => collect fun j => field ((atName xs c).get j)
    return ⟨variant xs (fun c j => (fs c j).val), e.symm ▸ BodyOf.variant (fun c j => (fs c j).property.1),
      fun c j => (fs c j).property.2⟩
  | _ => reject d.name.span "expected a variant or record"

def elaborateUsing (prior : Prior) (path : Key) (E : Env) (ds : List Surface.TypeDef) :
    Check {b : Batch path E ds // ∀ D, prior.Realizes D → b.labels.Ready D} := do
  let some first := ds.head? | reject default "empty type declaration"
  let ⟨scope, decls⟩ ← declareAll path E ds
  let H := header path ds scope
  let bs ← collect fun (i : H.Index) => body prior scope (H := H) head path (original i)
  let G : Group H := ⟨fun i => (bs i).val.body⟩
  let L : Labels G head := ⟨fun i => (bs i).val.slot⟩
  let some ok := L.check?
    | reject first.name.span "type group has a reused head or lacks a finite constructor witness"
  return ⟨⟨scope, decls, fun i => (bs i).val, fun i => (bs i).property.1, ok⟩,
    fun D h i c j => (bs i).property.2 c j D h⟩

def elaborate (path : Key) (E : Env) (ds : List Surface.TypeDef) : Check (Batch path E ds) :=
  (elaborateUsing (fun _ => none) path E ds).map Subtype.val

end Silmaril.Logic.Lem.Datatype.Indexed
