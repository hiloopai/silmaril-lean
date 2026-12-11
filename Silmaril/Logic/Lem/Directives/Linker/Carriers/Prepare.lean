module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Hooks

/-! # Preparing an opaque type followed by source representations

The datatype preparer owns all declarations and constructor allocations.
This pass extends its model just before a fresh abstract declaration. Each
representation is independently checked in the final model during linking.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Carriers
open Core Elaboration

structure Prepared where
  groups : Datatype.Adapter.Prepared
  bindings : List (Binding groups.types groups.ledger.heads)

/-- Protect the new head without making it visible. The datatype
declaration itself will introduce the source name. -/
def Prepared.bind (p : Prepared) (c : TypeCtor) (a : Ty c.arity)
    (fresh : c ∉ p.groups.ledger.heads) (safe : Datatype.Supported p.groups.ledger.heads a) : Prepared :=
  let keep := assign_agrees (D := p.groups.types) (rhs := a) fresh
  let q := p.groups.rebase _ keep
  let sub : p.groups.ledger.heads ⊆ c :: p.groups.ledger.heads := fun _ h => List.mem_cons_of_mem _ h
  let groups : Datatype.Adapter.Prepared := {q with
    ledger := {q.ledger with heads := c :: q.ledger.heads}
    covers := fun g mem _ h => sub (q.covers g mem h)
    coversNested := fun g mem => sub (q.coversNested g mem)
    coversIndexed := fun g mem _ h => sub (q.coversIndexed g mem h)}
  ⟨groups, Binding.fresh a fresh safe :: p.bindings.map (·.extend sub keep)⟩

/-- Only adjacent representations of the current opaque declaration.
The selector never edits the original list of declarations. -/
def candidates (t : Surface.Target) (x : String) : List Surface.Decl → List (List Surface.Param × Surface.Ty)
  | ⟨_, .directive (.typeRep dst p xs rhs)⟩ :: rest =>
    if components p != [x] then []
    else if t == dst then (xs, rhs) :: candidates t x rest
    else candidates t x rest
  | _ => []

def Prepared.allocate (p : Prepared) (s : Scope) (x : Surface.Name) (params xs : List Surface.Param)
    (rhs : Surface.Ty) : Check Prepared := do
  let some decl := typeFormals params | reject x.span "numeric opaque type parameters"
  let some ps := typeFormals xs | reject x.span "numeric type representation parameters"
  unless decl.length == ps.length && decide ps.Nodup do
    reject x.span "wrong arity or repeated type representation parameters"
  let c : TypeCtor := ⟨s.path, x.val, ps.length, 0⟩
  match lowerTypeIn s.visible ps (4 * rhs.span.stop.offset + 1) rhs with
  | .error e => .error e
  | .ok ⟨a, _⟩ =>
    if fresh : c ∉ p.groups.ledger.heads then
      if safe : (Datatype.Template.closed a).Uses p.groups.ledger.heads then
        .ok (p.bind c a fresh safe)
      else reject rhs.span "type representation depends on an unallocated head"
    else reject x.span "cannot replace a protected carrier"

/-- No default carrier for a fresh opaque subject without an unambiguous
selected source mapping. External interpretations belong to other clients. -/
def Prepared.before (p : Prepared) (t : Surface.Target) (s : Scope) (d : Surface.Decl)
    (rest : List Surface.Decl) : Check Prepared :=
  match d.val with
  | .types [⟨x, params, _, .opaque⟩] =>
    match candidates t x.val rest with
    | [(xs, rhs)] => p.allocate s x params xs rhs
    | [] => reject x.span "missing selected source type representation"
    | _ => reject x.span "multiple selected type representations"
  | .types ds =>
    if ds.any (fun d => d.body matches .opaque) then reject d.span "expected a single opaque type"
    else .ok p
  | _ => .ok p

/-- Allocation for a lexical block. Supply the ordinary datatype ledger
and scope, including already prepared imports. Every binding retains its
equation across the datatype preparer's protected extensions. -/
def prepareBlock (t : Surface.Target) :
    Nat → Prepared → Scope → List Surface.Decl → Check (Prepared × Scope)
  | _, p, s, [] => .ok (p, s)
  | 0, _, _, d :: _ => reject d.span "type preparation depth exhausted"
  | n+1, p, s, ⟨_, .moduleDef x ds⟩ :: rest => do
    let (q, child) ← prepareBlock t n p (s.enter x.val) ds
    prepareBlock t n q (s.leave x.val child) rest
  | n+1, p, s, d :: rest => do
    let q ← p.before t s d rest
    let start : Datatype.Adapter.Protected q.groups.types q.groups.ledger.heads :=
      ⟨q.groups, fun _ h => h, fun _ _ => rfl⟩
    let (out, scope) ← Datatype.Adapter.prepareScope t (n+1) start s [d]
    let bs := q.bindings.map (·.extend out.within out.agrees)
    prepareBlock t n ⟨out.plan, bs⟩ scope rest

def Prepared.rules (p : Prepared) (t : Surface.Target) : Rules :=
  (Carriers.rules t).union (p.groups.rules t) rfl

def Prepared.adapter (p : Prepared) (t : Surface.Target) : Adapter (p.rules t) p.groups.types :=
  (Carriers.adapter t p.bindings).combine (p.groups.adapter t) rfl

/-- Convenience preparation for a single initial file. Feed the original
parse to linkFilesWith, using this adapter or a larger shared policy. -/
def prepare (t : Surface.Target) (base : TypeModel) (f : Surface.File) : Check Prepared := do
  let some name := moduleName f | reject (origin f) "invalid module name"
  let groups ← Datatype.Adapter.prepare t base []
  let p := Prepared.mk groups []
  let scope := fileScope [] (World.start (p.rules t) groups.types) f name
  return (← prepareBlock t (4 * f.source.utf8ByteSize + 1) p scope f.decls).1

end Silmaril.Logic.Lem.Directives.Linker.Carriers
