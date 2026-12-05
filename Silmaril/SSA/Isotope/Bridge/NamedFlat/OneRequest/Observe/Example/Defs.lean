module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Example.Defs

/-! # Named RTL polling tables at the RTL universe

Registers and labels are `ULift Nat`, in `Type 1` as the RTL runner
requires. Every block does `r1 := poll(())` and cases on `r1`. On `inl` it
jumps to the next block with `()`. On `inr r3` it jumps to the shared exit
label `9` with `r3`. The entry jumps to block `0` with `()`.

- `rtl3`: blocks `0 → 1 → 2 → 0`.
- `rtl1`: one block `0 → 0`.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.ObserveExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)

/-- A register or label. -/
abbrev N (k : Nat) : ULift.{1} Nat := ⟨k⟩

/-- `r1 := poll(()); case r1 {r2 ⇒ br next ()} {r3 ⇒ br 9 r3}`. -/
def pollBlock (next : Nat) : CFG.Block (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  ⟨N 0, .let1 (N 1) (.app .poll .unit)
    (.term (.case (.val (.var (N 1))) (N 2) (.br (N next) .unit) (N 3) (.br (N 9) (.var (N 3)))))⟩

def rtl3 : CFG (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  ⟨.term (.br (N 0) .unit), [(N 0, pollBlock 1), (N 1, pollBlock 2), (N 2, pollBlock 0)]⟩

def rtl1 : CFG (ULift.{1} Nat) (ULift.{1} Nat) PollOp :=
  ⟨.term (.br (N 0) .unit), [(N 0, pollBlock 0)]⟩

end Silmaril.Isotope.Bridge.NamedFlat.ObserveExample
