module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Initialized.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized

open Core Core.Dynamics Skeleton
open GuardBinding.Semantics.Decision (wireName)

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}

abbrev Prepared.Skeleton (p : Prepared c file seed base) (u : Upstream) (es : List Emission) :=
  Skeleton.Certificate c (SlotRun.observations p.slot p.createId p.storeId) p.first u es

/-- Identify the upstream rows by their checked rooted occurrences, not by
matching values or by aligning the projected list with the Raw trace labels. -/
def Prepared.roles (p : Prepared c file seed base) (bs : List Binding) : Bool :=
  let site row root path id := (bs.find? (fun b => b.1.aid == row)).any fun b =>
    typedPath b == (root,path) && b.2.aid == id
  site 0 .initializer (Stage.path .create) p.createId &&
  site 1 .initializer (Stage.path .store) p.storeId &&
  site 2 .reader c.reader.guardPath p.first &&
  site 3 .reader c.reader.yesPath (p.first+1) &&
  site 4 .reader c.reader.noPath (p.first+2) &&
  site 5 .reader c.reader.resultPath (p.first+3)

/-- The selected graph in typed occurrence IDs. The initial row is checked
separately and is not an emitted store. No Raw CAT relation is asserted. -/
def Prepared.edges (p : Prepared c file seed base) (bs : List Binding) (g : Projected.Execution) : Bool :=
  let mapped name project expected := (g.relation "core" (wireName name)).any fun r =>
    ((if project then r.returned else r.upstreamActive).bind (renameEdges bs)).any (·.isPerm expected)
  let n := p.first
  (g.active.map Projected.Action.aid).isPerm [0,1,2,3,5] &&
  (g.projected.map Projected.Action.aid).isPerm [1,2,3,5] &&
  mapped "po" true [(p.storeId,n),(p.storeId,n+1),(p.storeId,n+3),(n,n+1),(n,n+3),(n+1,n+3)] &&
  mapped "asw" true [] &&
  mapped "rf" true [(p.storeId,n),(n+1,n+3)] &&
  mapped "co" false [(p.createId,p.storeId),(p.createId,n+1),(p.storeId,n+1)] &&
  mapped "co" true [(p.storeId,n+1)]

/-- Tie the compared graph to the structurally checked model matrices and
this very generator skeleton; the admission checker supplies their truth. -/
def Prepared.graphCheck (p : Prepared c file seed base) {u : Upstream} {es : List Emission}
    (k : p.Skeleton u es) (cat : CatSource.Capture) (d : Dependencies.Capture) (g : Projected.Execution) : Bool :=
  Projected.checkExecution g && Projected.agreesSource g cat &&
  Projected.agreesSkeleton g u && Projected.agreesDependencies g d && p.edges k.bindings g

/-- Checked assumptions on the pinned source, not on the model's output. -/
def Prepared.pin (p : Prepared c file seed base) : Bool :=
  p.old == 17 && c.reader.compare == 17 && c.reader.yes.literal == 23

abbrev footprintRows : List (Fin Branch.Rows) := [1,2,3,5]

def SharedSpan (v : ReturnJoin.Valuation) : Prop :=
  ∀ j ∈ footprintRows, v.rf.pnvi.location.baseIndex j.val = v.rf.pnvi.base ∧
    v.rf.pnvi.location.maxIndex j.val = v.rf.pnvi.base + 3

/-- Both footprints concern the linked global declaration: the Raw slot is
supplied by initialization; the PNVI index is local to the admitted model. -/
structure Comparison (p : Prepared c file seed base) (labels : Labels) (bs : List Binding)
    (g : Projected.Execution) (t : Admission.Table) (ret : ReturnJoin.Slice) : Prop where
  roles : p.roles bs = true
  rawReaderSites : sites 128 [] p.erased.body = some [(c.reader.guardPath, .pos, .load .na),
    (c.reader.yesPath, .neg, .store .na), (c.reader.noPath, .neg, .store .na),
    (c.reader.resultPath, .pos, .load .na)]
  edges : p.edges bs g = true
  graphAgrees : Admission.agreesGraph t g = true
  initialized : p.Initializes
  entrySlot : Mem.Concrete.InitializedInt.Holds p.slot.memory p.slot.id p.slot.addr 17
  reader : p.ReaderReturns labels 23
  selected : CatSource.Semantics.Selected t.valuation
  original : ReturnJoin.eval t.valuation ret ret.original = some (.loadedInt (.specified 23))
  span : SharedSpan t.valuation
  prefixPayload : t.valuation.rf.write.wval 1 = .int (.specified 17)
  armPayload : t.valuation.rf.write.wval 3 = .int (.specified 23)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized
