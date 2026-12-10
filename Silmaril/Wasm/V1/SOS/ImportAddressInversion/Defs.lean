module
public import Silmaril.Wasm.V1.SOS.ImportAddresses.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddressInversion
open ImportFamily ImportAddresses Silmaril.Wasm.Execution.Runtime
abbrev Policy (m l : Nat) := Replies m (NativeStore l)
abbrev History {m n l : Nat} (R : Policy m l) (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :=
  Segment R schedule [] (prepared a hn schedule).store
abbrev ResultPolicy {m n l : Nat} (R : Policy m l) (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) :=
  Outcome R schedule (prepared a hn schedule).store
/-- Only actual positive successful histories and returned outcomes, not D adequacy. -/
def Adequate {m n l : Nat} (host : NativeHost l) (R : Policy m l) (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) : Prop :=
  ∀ i remaining p s, History R a hn schedule (i :: remaining) p s →
    ∀ t r, host (token a i) s [] (.returned t r) ↔ R i s r t
/-- Actual supplied ADDRESS and its bound TOKEN at the precise pending native store. -/
def Lookup {m n l : Nat} (R : Policy m l) (a : Layout m n l) (hn : Bound n) (schedule : List (Fin m)) : Prop :=
  ∀ i remaining p s, History R a hn schedule (i :: remaining) p s →
    s.funcs[(target a i).value]? = some (.host ⟨[], []⟩ (token a i))
def trapped {m n l : Nat} (a : Layout m n l) (p : Values) (tail : List V1.Execution.Admin) (s : NativeStore l) :=
  wrap a s (V1.Execution.values p ++ .trap :: tail)

/-- A noninitial trap after an actual two-value reply; pure callback specification, not an evaluator. -/
def pairTrapReply (i : Fin 6) (count : Nat) : NativeResult :=
  if i.val == 0 && count == 1 then .trap
  else .values [.int .i32 (BitVec.ofNat 32 (100 * i.val + count)), .int .i32 900]
def fixtureHost : NativeHost 6 := runtimeHost pairTrapReply
def fixturePolicy : Policy 2 6 := replies exampleLayout fixtureHost
def rawPrefix : Values := [.int .i32 400, .int .i32 900]
def tail : List V1.Execution.Admin := nativeCalls ImportBindings.fourBound (physical exampleLayout [0])
def trapSite := pending exampleLayout ImportBindings.fourBound 1 [0] rawPrefix (first exampleLayout)
def trapRaw := trapped exampleLayout rawPrefix tail (second exampleLayout)
end Silmaril.Wasm.V1.SOS.ImportAddressInversion
