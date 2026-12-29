module

public import Silmaril.Data.OrderedSupport.Thms
meta import Silmaril.Data.OrderedSupport.Defs

/-!
# Executable checks for ordered finite supports

These examples exercise reversed and repeated declaration-order input and a
non-keyword type (`Nat`).  They use kernel reduction through `#guard`.
-/

namespace Silmaril.Data.OrderedSupport

open Silmaril.Data

#guard ((ofList [3, 1, 2, 1] : Silmaril.Data.OrderedSupport Nat (· < ·)).toList = [1, 2, 3])

private def natDescending (a b : Nat) : Prop := b < a

instance : DecidableRel natDescending := fun a b => inferInstanceAs (Decidable (b < a))

instance : IsStrictTotalOrder Nat natDescending := inferInstanceAs (IsStrictTotalOrder Nat (Function.swap (· < ·)))

#guard ((ofListBy natDescending [3, 1, 2, 1]).toList = [3, 2, 1])

example : ((ofList [4, 2, 4, 3] : Silmaril.Data.OrderedSupport Nat (· < ·)).toFinset : Finset Nat) = {2, 3, 4} := by
  rw [toFinset_ofList]
  decide

example : ((ofList [3, 1, 2, 1] : Silmaril.Data.OrderedSupport Nat (· < ·)).rank? 2).isSome := by
  rw [rank?_isSome]
  simp

end Silmaril.Data.OrderedSupport
