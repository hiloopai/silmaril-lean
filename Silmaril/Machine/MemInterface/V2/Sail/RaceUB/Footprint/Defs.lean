module

public import Silmaril.Machine.MemInterface.V2.Sail.While.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Thms

/-! # A static footprint criterion for WHILE over Sail requests -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Footprint

open Silmaril.X86.MemoryModel.Tso V2.X86
open While (Thread)

abbrev Code := While.Code x86Interface

/-- Bound every successful offer, even in reply-dependent continuations. -/
def Tree {A : Type} (allowed : XEvent Thread → Prop) (path : Thread) :
    Free.FreeI x86Interface A → Prop
  | .ret _ => True
  | .request c k => ∀ r e, Control.Observes path c r e →
      allowed e ∧ Tree allowed path (k r)

/-- Both branches and all loop iterations use the same persistent thread paths. -/
def Within (allowed : XEvent Thread → Prop) (path : Thread) : Code → Prop
  | .skip => True
  | .atom a => Tree allowed path a
  | .seq p q => Within allowed path p ∧ Within allowed path q
  | .ite b p q => Tree allowed path b ∧ Within allowed path p ∧ Within allowed path q
  | .whileDo b p => Tree allowed path b ∧ Within allowed path p
  | .par p q => Within allowed (path ++ [false]) p ∧ Within allowed (path ++ [true]) q

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Footprint
