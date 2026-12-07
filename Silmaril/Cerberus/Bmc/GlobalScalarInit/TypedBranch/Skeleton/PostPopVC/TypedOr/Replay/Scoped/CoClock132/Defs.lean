module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock140.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock132

/-- Check the exact installed frontier without assigning support to 131. -/
def frontier (r : Result) : Bool :=
  Asserted.sourceRef r.packet (.slot 377) == some 1284 &&
  Asserted.sourceRef r.packet (.slot 376) == some 1283 &&
  r.table.lookup 134 == some ⟨1284,[],[.slot 377]⟩ &&
  r.table.lookup 139 == some ⟨1283,[],[.slot 376]⟩ &&
  r.table.lookup 138 == some ⟨7573,[],[.slot 376]⟩ &&
  [(1284,[1186,17]),(1283,[1195,17]),(7573,[17,1195])].all
    (fun (ref,cs) => Guard13.childrenAt r.terms ref cs) &&
  meaning r.terms 1284 == some (clockCmp "gt" (coClockTerm (eventCtor "1")) (intLitTerm "0")) &&
  meaning r.terms 1283 == some (eqTerm intSort (coClockTerm (eventCtor "0")) (intLitTerm "0")) &&
  meaning r.terms 7573 == some (eqTerm intSort (intLitTerm "0") (coClockTerm (eventCtor "0")))

def paths (r : Result) : Bool :=
  [(8043,[8040,8042,8015]),(8040,[1186,17]),(8042,[8041]),(8041,[1195,17]),(8015,[8001])].all
    (fun (ref,cs) => Guard13.childrenAt r.terms ref cs) &&
  meaning r.terms 8043 == some (coClockSignClause (eventCtor "1") (eventCtor "0"))

def wiring (p : LinkedPacket) (wire : ByteArray) : Bool := Id.run do
  let some (_, rows, _) := decode p wire | return false
  match rows.filter (fun r => [132,134,138,139].contains r.ordinal) with
  | [⟨134,1284,.core .asserted⟩, ⟨139,1283,.core .asserted⟩, ⟨138,7573,.core (.symm 139)⟩,
     ⟨132,8043,.coClockSign 1186 1195⟩] => return true
  | _ => return false

structure Linked (r : Result) (wire sidecar : ByteArray) where
  earlier : CoClock140.Linked r wire sidecar
  exactFrontier : frontier r = true
  exactPaths : paths r = true
  exactWiring : wiring r.packet wire = true
  clause : r.table.lookup 132 = some ⟨8043,[],[]⟩

def link (r : Result) (wire sidecar : ByteArray) : Option (Linked r wire sidecar) := do
  let earlier ← CoClock140.link r wire sidecar
  if h : frontier r = true ∧ paths r = true ∧ wiring r.packet wire = true ∧
      r.table.lookup 132 = some ⟨8043,[],[]⟩ then
    some ⟨earlier,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock132
