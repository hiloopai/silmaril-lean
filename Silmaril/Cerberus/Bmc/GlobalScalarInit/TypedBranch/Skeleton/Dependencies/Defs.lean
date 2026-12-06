module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Activity.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Dependencies

open Preexec Silmaril.Logic.Smt

structure Capture where
  functionKey : Nat
  raw : DependencyCandidates
  projected : DependencyCandidates

private def natural : SE → Option Nat
  | .atom s => s.toNat?
  | _ => none

private def edges (xs : List SE) : Option Edges := xs.mapM fun
  | .list [a,b] => do return (← natural a, ← natural b)
  | _ => none

/-- Sidecar at the same `mk_preexec` boundary as the skeleton. Both inputs
and outputs are serialized as ordered lists, including empty lists. -/
def decode (input : String) : Option Capture := do
  if input.utf8ByteSize > 128 * 1024 then none else
    let some [.list [.atom "dependencies-v1",
        .list [.atom "stage", .atom "conc-actions-after-mk-preexec-before-memory"],
        .list [.atom "pin", .atom "b3e11ea334e95359907d4abf9194f0e7fedc6c6a"],
        .list [.atom "function-key", fn],
        .list [.atom "raw-addr", .list ra], .list [.atom "raw-data", .list rd],
        .list [.atom "raw-ctrl", .list rc], .list [.atom "addr", .list a],
        .list [.atom "data", .list d], .list [.atom "ctrl", .list c]]] :=
      readForms input.toUTF8.data.toList | none
    return ⟨← natural fn, ⟨← edges ra, ← edges rd, ← edges rc⟩, ⟨← edges a, ← edges d, ← edges c⟩⟩

/-- Check the actual stable `in_po` filter, not set equality or equality of
the raw and projected lists. Cross-thread raw edges are not dropped here
except by this filter. Reject non-carrier, reflexive or repeated edges. -/
def valid (u : Upstream) (d : Capture) : Bool :=
  let ids := u.rows.map Branch.SkeletonV1.Row.id
  let validEdges := fun (es : Edges) => es.length == es.eraseDups.length &&
    es.all (fun (a,b) => a != b && ids.contains a && ids.contains b)
  d.functionKey == u.functionKey &&
    [d.raw.addr, d.raw.data, d.raw.ctrl, d.projected.addr, d.projected.data, d.projected.ctrl].all validEdges &&
    d.projected.addr == d.raw.addr.filter u.po.contains &&
    d.projected.data == d.raw.data.filter u.po.contains &&
    d.projected.ctrl == d.raw.ctrl.filter u.po.contains &&
    d.raw.ctrl == u.rawCtrl && d.projected.ctrl == u.ctrl

/-- Transport the exact list in each dependency category. -/
@[expose] def Renames (bs : List Binding) (upstream lean : DependencyCandidates) : Prop :=
  renameEdges bs upstream.addr = some lean.addr ∧ renameEdges bs upstream.data = some lean.data ∧
    renameEdges bs upstream.ctrl = some lean.ctrl

instance (bs : List Binding) (u l : DependencyCandidates) : Decidable (Renames bs u l) :=
  by unfold Renames; infer_instance

def projected (s : Branch.Shape) : DependencyCandidates :=
  ⟨s.preexec.addr, s.preexec.data, s.preexec.ctrl⟩

variable {c : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Upstream} {es : List Emission}

structure Checks (k : Certificate c o first u es) (d : Capture) : Type where
  valid : Dependencies.valid u d = true
  raw : Renames k.bindings d.raw (k.shape.source 0).deps
  projected : Renames k.bindings d.projected (Dependencies.projected k.shape)

def check (k : Certificate c o first u es) (d : Capture) : Option (Checks k d) :=
  if h : valid u d = true ∧ Renames k.bindings d.raw (k.shape.source 0).deps ∧
      Renames k.bindings d.projected (projected k.shape) then
    some ⟨h.1,h.2.1,h.2.2⟩
  else none

open GuardBinding Semantics in
/-- Bundle the dependency checks and both guard recognizers around the same
carrier/order/provenance certificate `k`. This contains no model facts. -/
structure StaticActivity (k : Certificate c o first u es) (d : Capture) (g : GuardBinding.Capture) where
  dependencies : Checks k d
  link : Linked k g
  decision : Decision.Matches g k.shape.body.compare link.guardLoad
  activity : Activity.Matches k g

open GuardBinding Semantics in
def checkStaticActivity (k : Certificate c o first u es) (d : Capture) (g : GuardBinding.Capture) :
    Option (StaticActivity k d g) := do
  let deps ← check k d
  let l ← link k g
  if h : Decision.Matches g k.shape.body.compare l.guardLoad ∧ Activity.Matches k g then
    some ⟨deps,l,h.1,h.2⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Dependencies
