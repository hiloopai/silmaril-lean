module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Defs
public import Silmaril.Cerberus.Bmc.GenericExtraction.Cached.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.Defs
public import Silmaril.Cerberus.Bmc.ScalarRfSmt.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec PreexecCat ConcreteRC11 WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}

/-- Model-side location data is deliberately separate from the Raw slot.
Only the checked source declaration is shared; no equality of addresses or
allocation IDs between the two memory models is assumed. -/
structure LocationInput (p : TypedProfile.FileProjection) where
  evaluated : Projected
  declaration : evaluated.sourceDecl = p.global

/-- Fresh names for this input to the pinned checker, not the upstream ID
allocator's output. Preserve all evaluated initializer fields except IDs. -/
def LocationInput.named (l : LocationInput p) : Projected where
  sourceDecl := l.evaluated.sourceDecl
  observed := {l.evaluated.observed with createId := 0, storeId := 1}
  checked := ⟨(by decide : (0 : Nat) ≠ 1),l.evaluated.checked.2⟩

def rankId {n : Nat} (r : Rank n) : ActionId := r.val+1

def rootPath (a : Ranked.Projection q slot) : Option (Rank a.rows.length) → Branch.PathRoot × CoreAdapter.Path
  | none => (.initializer,Stage.path .create)
  | some r => a.path r

def body (a : Ranked.Projection q slot) : Branch.Body :=
  let site := fun r => (⟨rankId r,(a.path r).2⟩ : Branch.Site)
  ⟨site a.guardRank,site a.yesRank,site a.noRank,site a.resultRank,q.body.spine.reader.compare,
    q.body.spine.reader.yes.literal,q.body.spine.reader.no.literal⟩

def walk (a : Ranked.Projection q slot) : Fragment Branch.ReadValues :=
  a.prefixRanks.foldr (fun r tail => Fragment.seq
    ⟨[⟨rankId r,.pos,fun _ => true,"store-na"⟩],[]⟩ tail) (body a).walk

def source (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) : SourceInput Branch.ReadValues :=
  let w := walk a
  l.named.source tid ⟨w.actions,tid+1,fun _ => tid,fun _ => none,w.order,⟨[],[],(body a).ctrl⟩⟩

def preexec (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) : Preexecution Branch.ReadValues :=
  (source a l tid).build

def valuation (a : Ranked.Projection q slot) : Branch.ReadValues :=
  ⟨q.body.spine.last a.initValue,q.body.spine.result a.initValue⟩

/-- Explicit initializer `Store` is ordinary, whereas `Create` contributes
an unspecified initial-thread write. No Raw allocation ID is a vertex ID. -/
def describe (a : Ranked.Projection q slot) (tid : Nat) : Fin (a.rows.length+2) → Event :=
  Fin.cases ⟨.initial,.store .na⟩ (fun r => ⟨.ordinary tid,formOf (a.carrier.op r)⟩)

def expectedActivity (a : Ranked.Projection q slot) (tid : Nat) : Fin (a.rows.length+2) → Bool :=
  Fin.cases true (a.fixed tid).active

def expectedPo (a : Ranked.Projection q slot) : Edges :=
  cartesian [1] ((walk a).actions.map Action.id) ++ (walk a).order

def ActiveOrdinaryPo (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) : Prop :=
  ∀ r s : Rank a.rows.length, r ≠ 0 → s ≠ 0 → (a.fixed tid).active r = true → (a.fixed tid).active s = true →
    rawB (preexec a l tid).po (rankId r) (rankId s) = (a.fixed tid).structural .po r s

instance (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) : Decidable (ActiveOrdinaryPo a l tid) := by
  unfold ActiveOrdinaryPo
  infer_instance

/-- Check the indexed view and the partition/filter boundary as well as
building the existing same-location equations on the one supplied span.
The walk first emits cross-thread initialization candidates, but only the
explicit initializer store participates in ordinary `po`. -/
structure Inventory (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) : Type where
  ids_eq : ids (preexec a l tid) = List.range (a.rows.length+2)
  initial_eq : (preexec a l tid).initialActions.map Action.id = [0]
  active_eq : ∀ v : Fin (a.rows.length+2), activeB (preexec a l tid) (valuation a) v.val = expectedActivity a tid v
  po_eq : (preexec a l tid).po = expectedPo a
  asw_eq : (preexec a l tid).asw = []
  ctrl_eq : (preexec a l tid).ctrl = (body a).ctrl
  ordinaryPo : ActiveOrdinaryPo a l tid

instance (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) :
    Decidable (∀ v : Fin (a.rows.length+2), activeB (preexec a l tid) (valuation a) v.val = expectedActivity a tid v) :=
  inferInstance

def checkInventory (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) : Option (Inventory a l tid) :=
  let e := preexec a l tid
  if h : ids e = List.range (a.rows.length+2) ∧ e.initialActions.map Action.id = [0] ∧
      (∀ v : Fin (a.rows.length+2), activeB e (valuation a) v.val = expectedActivity a tid v) ∧
      e.po = expectedPo a ∧ e.asw = [] ∧ e.ctrl = (body a).ctrl ∧ ActiveOrdinaryPo a l tid then
    some ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  else none

namespace Inventory

variable {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

theorem width (i : Inventory a l tid) : (ids (preexec a l tid)).length = a.rows.length+2 := by
  rw [i.ids_eq,List.length_range]

def vertex (i : Inventory a l tid) (v : Fin (a.rows.length+2)) : Vertex (preexec a l tid) := v.cast i.width.symm

def event (i : Inventory a l tid) (v : Vertex (preexec a l tid)) : Event := describe a tid (v.cast i.width)

def path (i : Inventory a l tid) (v : Vertex (preexec a l tid)) : Branch.PathRoot × CoreAdapter.Path :=
  rootPath a (Fin.cases none some (v.cast i.width))

def locKind (i : Inventory a l tid) (v : Vertex (preexec a l tid)) := (i.event v).form.kind

end Inventory

structure Checked (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) where
  inventory : Inventory a l tid
  loc : Cat.Matrix (ids (preexec a l tid)).length
  location_eq : SameLoc.build inventory.locKind (fun _ => l.evaluated.span) = some loc

def check (a : Ranked.Projection q slot) (l : LocationInput p) (tid : Nat) : Option (Checked a l tid) := do
  let i ← checkInventory a l tid
  match h : SameLoc.build i.locKind (fun _ => l.evaluated.span) with
  | none => none
  | some loc => some ⟨i,loc,h⟩

namespace Checked

variable {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

def sites (g : Checked a l tid) : ScalarRfSmt.Sites (ids (preexec a l tid)).length := fun i =>
  if (i.cast g.inventory.width).val = 0 then none else
    some ⟨.int,l.evaluated.pointer.2.index,l.evaluated.observed.lo,l.evaluated.observed.hi⟩

def values (g : Checked a l tid) : CoreVariadic.ScalarValues (ids (preexec a l tid)).length :=
  ⟨fun i => Fin.cases none (fun r =>
    if r = a.guardRank then some (valuation a).guard else if r = a.resultRank then some (valuation a).result else none)
    (i.cast g.inventory.width),
   fun i => Fin.cases none (fun r => match a.carrier.op r with | .read => none | .write z _ => some z)
    (i.cast g.inventory.width)⟩

def baseMetadata (g : Checked a l tid) : PreexecSmt.Metadata (preexec a l tid) :=
  ⟨g.inventory.event,g.loc,⟨fun i => i.val == 0,fun _ _ => false,fun _ => false,fun _ => none,fun _ _ => false⟩⟩

def metadata (g : Checked a l tid) : PreexecSmt.Metadata (preexec a l tid) :=
  let m := g.baseMetadata
  let v := (ScalarRfSmt.decodedFixed g.sites (m.fixed (valuation a)) g.values).value
  {m with value := {v with wholeWriteUnspecified := m.value.wholeWriteUnspecified}}

def candidate (g : Checked a l tid) (w : Choices (ids (preexec a l tid)).length) : ConcreteRC11.Candidate (ids (preexec a l tid)).length :=
  g.metadata.candidate w

def extractCached (g : Checked a l tid) (w : Choices (ids (preexec a l tid)).length) (display : Bool) :
    Except Cat.Error GenericExtraction.Outcome := GenericExtraction.Cached.extract (preexec a l tid) (valuation a) (g.candidate w) display

end Checked
end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
