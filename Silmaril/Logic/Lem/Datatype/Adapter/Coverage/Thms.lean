module

public import Silmaril.Logic.Lem.Datatype.Adapter.Coverage.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Coverage.Paths
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Coverage.Routes

/-! # Certified coverage routes at the installed nominal carriers -/

public section
namespace Silmaril.Logic.Lem.Datatype.Adapter.Coverage
open Core
variable {D : TypeModel} {n : Nat} (T : Table D) (b : Branch D n)
  (ok : Tracks b.law b.index T) {F : Fragment} {M : @Model D F}
  (f : Pattern.Includes M b.law.model)

theorem unfolding : (observations T).named = (step T (observations T)).named :=
  Proofs.unfolding T

def literalRoute (hz : (b.group.layout b.index b.tag).arity = 0) :
    letI := observations T
    Pattern.Route M (.literal (Group.useOp f b.sizes b.index b.tag b.args (.literal hz))) :=
  letI := observations T
  { guard := guard b.tag
    path := []
    sound δ x hit := ⟨x, ⟨Proofs.literal T b ok δ x f hz hit, rfl⟩, fun _ => rfl⟩ }

def payloadRoute (hn : (b.group.layout b.index b.tag).arity ≠ 0) :
    letI := observations T
    Pattern.Route M (.ctor (Group.useOp f b.sizes b.index b.tag b.args .make)) :=
  letI := observations T
  { guard := guard b.tag
    path := slotPath 0
    sound δ x hit := Proofs.constructor T b ok δ x f hn hit }

def fieldRoute (single : ∀ d, d = b.tag) (j : b.Slot) :
    letI := observations T
    Pattern.Route M (.field (Group.useOp f b.sizes b.index b.tag b.args (.get j))) :=
  letI := observations T
  { guard := []
    path := slotPath (j.val+1)
    sound δ x _ := ⟨_, rfl, Proofs.field T b ok δ x f single j⟩ }

def constructor : letI := observations T; Pattern.Constructor M b.self :=
  letI := observations T
  if hz : (b.group.layout b.index b.tag).arity = 0 then
    .constant {Group.constant f b.sizes b.index b.tag b.args hz with
      route? := some (literalRoute T b ok f hz)}
  else
    .applied ((b.group.layout b.index b.tag).arity - 1) _ _
      {Group.view f b.sizes b.index b.tag b.args hz with
        route? := some (payloadRoute T b ok f hz)}

end Silmaril.Logic.Lem.Datatype.Adapter.Coverage
