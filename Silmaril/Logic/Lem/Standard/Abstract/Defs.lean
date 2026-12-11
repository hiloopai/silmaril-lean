module

public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Prepare
public import Silmaril.Logic.Lem.Library.Structural.Defs

/-! # Interpreting the abstract types of Cmm in the shared datatype model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Abstract
open Core Datatype Elaboration Directives.Linker

def head (x : String) : TypeCtor := ⟨["Cmm"], x, 0, 0⟩

/-- These are the three HOL choices in Cmm. Isabelle can use the same
carriers for its abstract types without selecting any source substitution. -/
def replacement? : Key → Option (String × String)
  | ["Cmm", "tid"] => some ("tid_hol", "Tid_hol")
  | ["Cmm", "location"] | ["Cmm", "cvalue"] => some ("location_hol", "Loc_hol")
  | _ => none

def wrapper (x ctor : String) (old : List TypeCtor) : Datatype.Adapter.Schema :=
  let H : Header := ⟨["Cmm"], [x], 0, 0, old⟩
  ⟨H, ⟨fun _ => .variant [ctor] fun _ => ⟨1, fun _ => .atom ⟨.nat, trivial⟩⟩⟩⟩

/-- The datatype ledger stays lexical. Each equation is over the
same final model as the regular and indexed constructor witnesses. -/
structure Plan (I : TypeModel) (heads : List TypeCtor) extends Datatype.Adapter.Protected I heads where
  bindings : List (Carriers.Binding plan.types plan.ledger.heads) := []

variable {I : TypeModel} {hs : List TypeCtor}

def Plan.bind? (q : Plan I hs) (c : TypeCtor) (rhs : Ty c.arity) : Option (Plan I hs) :=
  if fresh : c ∉ q.plan.ledger.heads then
    if safe : (Template.closed rhs).Uses q.plan.ledger.heads then
      let b := (Carriers.Prepared.mk q.plan q.bindings).bind c rhs fresh safe
      some ⟨⟨b.groups, fun _ h => List.mem_cons_of_mem _ (q.within h),
        fun k hk => (Carriers.assign_agrees fresh k (q.within hk)).trans (q.agrees k hk)⟩, b.bindings⟩
    else none
  else none

def Plan.before (q : Plan I hs) (g : Datatype.Adapter.Family) : Option (Plan I hs) := do
  let some (x, ctor) := replacement? g.first | return q
  let c := head (g.first.getLastD "")
  unless (g.schema.header.names.isEmpty && g.schema.header.old.contains c) do none
  unless (Library.Structural.findGroup q.plan (wrapper x ctor)).isSome do none
  q.bind? c (.named (head x) Fin.elim0 Fin.elim0)

/-- Reuse the checked schemas, including the lexical table saved for
each one. Groups following a new binding must be realized over it. -/
def Plan.extend (q : Plan I hs) (D : TypeModel) (heads : List TypeCtor)
    (sub : q.plan.ledger.heads ⊆ heads) (same : Agrees q.plan.ledger.heads D q.plan.types) : Plan I hs :=
  let p := q.plan.rebase D same
  let next := { p with
    ledger := { p.ledger with heads }
    covers := fun g hg _ h => sub (p.covers g hg h)
    coversIndexed := fun g hg _ h => sub (p.coversIndexed g hg h) }
  ⟨⟨next, fun _ h => sub (q.within h), fun c h => (same c (q.within h)).trans (q.agrees c h)⟩,
    q.bindings.map (·.extend sub same)⟩

def Plan.regular (q : Plan I hs) (g : Datatype.Adapter.Family) : Option (Plan I hs) := do
  let p ← q.before g
  let G := g.schema
  let some ok := G.group.check? | none
  if keeps : p.plan.ledger.heads ⊆ G.header.old then
    let r := p.extend (ok.install p.plan.types) G.protectedHeads
      (fun _ h => List.mem_append_right _ (keeps h)) (fun c h => ok.agrees _ c (keeps h))
    return { r with plan := { r.plan with
      families := g :: r.plan.families
      realizes := List.forall_mem_cons.mpr ⟨ok.realizes _, r.plan.realizes⟩
      covers := List.forall_mem_cons.mpr ⟨fun _ h => h, r.plan.covers⟩ } }
  else none

def Plan.indexed (p : Plan I hs) (g : Indexed.Family) : Option (Plan I hs) := do
  let G := g.schema
  let some ok := Indexed.Labels.check? G.group G.heads | none
  if keeps : p.plan.ledger.heads ⊆ G.header.old then
    let r := p.extend (G.labels.install p.plan.types ok) G.protectedHeads
      (fun _ h => List.mem_append_right _ (keeps h)) (fun c h => G.labels.agrees _ ok c (keeps h))
    return { r with plan := { r.plan with
      indexed := g :: r.plan.indexed
      realizesIndexed := List.forall_mem_cons.mpr ⟨G.labels.realizes _ ok, r.plan.realizesIndexed⟩
      coversIndexed := List.forall_mem_cons.mpr ⟨fun _ h => h, r.plan.coversIndexed⟩ } }
  else none

/-- Interleave the two newest-first logs by the size of the preceding
ledger. A new head strictly increases it. Each step checks inclusion. -/
def Plan.allocate (p : Plan I hs) (groups : List Datatype.Adapter.Family)
    (indexed : List Indexed.Family) : Option (Plan I hs) :=
  let steps := groups.reverse.map Sum.inl ++ indexed.reverse.map Sum.inr
  let count := Sum.elim (fun (f : Datatype.Adapter.Family) => f.before.heads.length)
    (fun (f : Indexed.Family) => f.before.heads.length)
  (steps.mergeSort (fun x y => count x ≤ count y)).foldlM (fun q => Sum.elim q.regular q.indexed) p

def allocate? (q : Datatype.Adapter.Protected I hs) : Option (Plan I hs) := do
  unless q.plan.families.any (fun g => (replacement? g.first).isSome) do none
  let p : Plan I hs := ⟨⟨.empty I {q.plan.ledger with heads := hs} q.plan.builtins,
    fun _ h => h, fun _ _ => rfl⟩, []⟩
  let r ← p.allocate q.plan.families q.plan.indexed
  if sub : r.plan.ledger.heads ⊆ q.plan.ledger.heads then
    return r.extend r.plan.types q.plan.ledger.heads sub (fun _ _ => rfl)
  else none

/-- A missing binding leaves the opaque declaration ineligible for linking. -/
def allocate (q : Datatype.Adapter.Protected I hs) : Plan I hs :=
  (allocate? q).getD ⟨q, []⟩

end Silmaril.Logic.Lem.Standard.Abstract
