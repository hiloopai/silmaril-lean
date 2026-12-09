module
public import Silmaril.Wasm.V1.SOS.ImportFamily.Thms
public import Silmaril.Wasm.V1.Execution.Inversion
public import Silmaril.Wasm.V1.Execution.Callout
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite
open ImportFamily Silmaril.Wasm.Execution.Runtime
abbrev Policy (k : Nat) := Replies k (NativeStore k)
abbrev History {k : Nat} (R : Policy k) (hk : Bound k) (schedule : List (Fin k)) :=
  Segment R schedule [] (prepared hk schedule).store
abbrev ResultPolicy {k : Nat} (R : Policy k) (hk : Bound k) (schedule : List (Fin k)) :=
  Outcome R schedule (prepared hk schedule).store

/-- Returned adequacy ONLY at actual positive successful policy histories; no D condition. -/
def Adequate {k : Nat} (host : NativeHost k) (R : Policy k) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i remaining p s, History R hk schedule (i :: remaining) p s →
    ∀ t r, host i s [] (.returned t r) ↔ R i s r t
/-- Precise unresolved-head identity at its actual reached native store, not WF/frontier. -/
def Lookup {k : Nat} (R : Policy k) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i remaining p s, History R hk schedule (i :: remaining) p s → s.funcs[i.val]? = some (.host ⟨[], []⟩ i)

/-- Only successful NONFINAL replies require lookup at the actual next head/store. -/
def LookupAfter {k : Nat} (R : Policy k) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i next remaining p s q t, History R hk schedule (i :: next :: remaining) p s →
    R i s (.values q) t → t.funcs[next.val]? = some (.host ⟨[], []⟩ next)

def parked {k : Nat} (hk : Bound k) (i : Fin k) (remaining : List (Fin k)) (p : Values) (s : NativeStore k) :=
  nativeWrap s (V1.Execution.values p ++ .invoke (address i) :: nativeCalls hk remaining)
def trapped {k : Nat} (p : Values) (tail : List V1.Execution.Admin) (s : NativeStore k) :=
  nativeWrap s (V1.Execution.values p ++ .trap :: tail)

inductive Control (k : Nat) where
  | entry
  | body (remaining : List (Fin k)) (p : Values) (s : NativeStore k)
  | parked (i : Fin k) (remaining : List (Fin k)) (p : Values) (s : NativeStore k)
  | trapped (p : Values) (tail : List V1.Execution.Admin) (s : NativeStore k)
  | frame (s : NativeStore k) (r : NativeResult)
  | done (s : NativeStore k) (r : NativeResult)
def config {k : Nat} (hk : Bound k) (schedule : List (Fin k)) : Control k → V1.Execution.Config (Fin k)
  | .entry => NoStart.initial (prepared hk schedule)
  | .body remaining p s => nativeBody hk remaining p s
  | .parked i remaining p s => parked hk i remaining p s
  | .trapped p tail s => trapped p tail s
  | .frame s r => nativeResultFrame s r
  | .done s r => nativeDone s r
def Admitted {k : Nat} (R : Policy k) (hk : Bound k) (schedule : List (Fin k)) : Control k → Prop
  | .entry => True
  | .body remaining p s => History R hk schedule remaining p s
  | .parked i remaining p s => History R hk schedule (i :: remaining) p s
  | .trapped _ _ s => ResultPolicy R hk schedule s .trap
  | .frame s r => ResultPolicy R hk schedule s r
  | .done s r => ResultPolicy R hk schedule s r ∧ CallerStart.VoidResult r

def callout {k : Nat} (hk : Bound k) (i : Fin k) (remaining : List (Fin k)) (p : Values) : Callout (Fin k) V1.Instr :=
  ⟨.frame 0 (nativeFrame k) (.label 0 [] (.seq p .hole (nativeCalls hk remaining))), address i, ⟨[], []⟩, i, []⟩

/-- Add actual native D alternatives; returned replies remain unchanged. No global trace assertion. -/
def withD {k : Nat} (host : NativeHost k) : NativeHost k :=
  fun i s args out => host i s args out ∨ (args = [] ∧ out = .diverged)

/-- Concrete native fixture stores, not an evaluator. -/
def first : NativeStore 3 := nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store
def second : NativeStore 3 := nativeBump ⟨2, by decide⟩ first
def third : NativeStore 3 := nativeBump ⟨1, by decide⟩ second
def fourth : NativeStore 3 := nativeBump ⟨0, by decide⟩ third
def rawPrefix : Values := [.int .i32 0, .int .i32 201]
def rawFinal : Values := rawPrefix ++ [.int .i32 102, .int .i32 3]
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite
