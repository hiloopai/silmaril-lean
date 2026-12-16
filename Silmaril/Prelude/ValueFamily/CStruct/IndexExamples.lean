module

import Silmaril.Prelude.ValueFamily.CStruct.Index
import Silmaril.Prelude.ValueFamily.CStruct.Descriptors
import Silmaril.Prelude.ValueFamily.CStruct.Examples

/-! # Numeric order, typed keys and bounds -/

namespace Silmaril.ValueFamily.CStruct.Descriptors

example {Fam : Type _} {A α : Type} {abi : A} (F : Fam) [Family.{_,0,0} F]
    [Ordered F] [Uniform F α] (x : CStruct abi F) (i : Fin (Ordered.count F)) :
    HEq x[i] (x.get (fromFin F i)) := getElem_eq_get x i.val i.isLt

local instance (n : Nat) : Uniform (Format.words n) UInt32 := ⟨fun _ => rfl⟩

example (n : Nat) (x : CStruct sysv (Format.words n)) (i : Fin (Ordered.count (Format.words n))) :
    x[i] = x.get i.rev := rfl

example (x : CStruct sysv (Format.words 3) true) :
    x[0] = x.get (2 : Fin 3) := rfl

example (x : CStruct sysv (Format.words 0)) : x[0]? = none := rfl

example (_x : CStruct sysv (Format.words 3)) : True := by
  fail_if_success have : UInt32 := _x[3]
  trivial

example : Examples.header[fieldKey Examples.Header (Sum.inr (0 : Fin 1))] = (1 : UInt8) := rfl

example : True := by
  fail_if_success have : UInt32 := Examples.header[0]'(by decide)
  trivial

end Silmaril.ValueFamily.CStruct.Descriptors
