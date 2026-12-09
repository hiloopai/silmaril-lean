module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.NativeSlots172173

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native

open Bounds.Realization.Lower (ambient)
open Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC

/-- Ambient evaluation of slot 172 uses standard equality and the exact
allocated operation on literal 1 and the installed address constant. -/
theorem ambient172 {r : Result} {q : Linked r} (c : Checked q) (M : UModel (ambient r.packet)) :
    M.Holds (elaborated172 c) ↔ pointerValue (reduct c M) = allocatedValue (reduct c M) :=
  NativeSlots172173.ambient172 c M

/-- Ambient evaluation of slot 173 shares the pointer operation with slot 172. -/
theorem ambient173 {r : Result} {q : Linked r} (c : Checked q) (M : UModel (ambient r.packet)) :
    M.Holds (elaborated173 c) ↔ aliasValue (reduct c M) = pointerValue (reduct c M) :=
  NativeSlots172173.ambient173 c M

/-- The exact operand assignments agree after projection, including the
constructed pointer; the coherence premise is about the operation, not a
premise asserting agreement of the two installed Boolean formulas. -/
theorem assignment {r : Result} {q : Linked r} (c : Checked q)
    (M : UModel (ambient r.packet)) (d : Coherent (reduct c M)) (m : Replay.Model) :
    pnviDenote (restrict d m) q.pointer = d.pointer (pointerValue (reduct c M)) ∧
    pnviDenote (restrict d m) q.aliased = d.pointer (aliasValue (reduct c M)) ∧
    pnviDenote (restrict d m) q.allocated = d.pointer (allocatedValue (reduct c M)) :=
  NativeSlots172173.assignment c M d m

/-- Conditional on both linked assertions being satisfied by the same ambient
interpretation, and on the allocated operation's coherence, the checked parent
holds after projection. This neither constructs a native installed-query model
nor identifies the proof-only null constructor with an ambient operation. -/
theorem projected_nonnull {dag asserted table : ByteArray} {r : Result}
    (h : validate dag asserted table = some r) {q : Linked r} (c : Checked q)
    (M : UModel (ambient r.packet)) (d : Coherent (reduct c M)) (m : Replay.Model)
    (b : M.Holds (elaborated172 c)) (a : M.Holds (elaborated173 c)) :
    d.pointer (aliasValue (reduct c M)) ≠ .null :=
  NativeSlots172173.projected_nonnull h c M d m b a

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native
