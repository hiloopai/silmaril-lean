module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Thms
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces
open ImportFamily Silmaril.Wasm.Execution.Runtime V1.Execution

/-- Count only unresolved source calls, never values or administrative invokes. -/
def sourceCalls : List Admin → Nat
  | [] => 0
  | .source (.call _) :: rest => sourceCalls rest + 1
  | _ :: rest => sourceCalls rest

/-- Native code rank; only the checked-family control shapes are certified below. -/
def codeRank (scheduleLength : Nat) : List Admin → Nat × Nat
  | [.invoke _] => (2 * scheduleLength + 3, 0)
  | [.frame _ _ [.label _ _ body]] =>
    match firstRedex body with
    | none => (2, 0)
    | some (.source (.call _)) => (2 * sourceCalls body + 2, 0)
    | some (.invoke _) => (2 * sourceCalls body + 3, 0)
    | some .trap => (2, body.length)
    | _ => (0, 0)
  | [.frame _ _ _] => (1, 0)
  | _ => (0, 0)
def rank {k : Nat} (schedule : List (Fin k)) (c : V1.Execution.Config (Fin k)) := codeRank schedule.length c.code

def controlRank {k : Nat} (schedule : List (Fin k)) : ImportFamilyNativeFinite.Control k → Nat × Nat
  | .entry => (2 * schedule.length + 3, 0)
  | .body remaining _ _ => (2 * remaining.length + 2, 0)
  | .parked _ remaining _ _ => (2 * remaining.length + 3, 0)
  | .trapped p tail _ => (2, p.length + tail.length + 1)
  | .frame _ _ => (1, 0)
  | .done _ _ => (0, 0)
def Lt (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- Eligibility names the SAME actual native configuration, history, prefix, token and store. -/
def Eligible {k : Nat} (host : NativeHost k) (R : ImportFamilyNativeFinite.Policy k)
    (hk : Bound k) (schedule : List (Fin k)) (c : V1.Execution.Config (Fin k)) : Prop :=
  ∃ i remaining p s, ImportFamilyNativeFinite.History R hk schedule (i :: remaining) p s ∧
    c = ImportFamilyNativeFinite.parked hk i remaining p s ∧ host i s [] .diverged

def ReachedD {k : Nat} (host : NativeHost k) (R : ImportFamilyNativeFinite.Policy k)
    (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∃ i remaining p s, ImportFamilyNativeFinite.History R hk schedule (i :: remaining) p s ∧ host i s [] .diverged

/-- Optional native D policy adequacy, DISTINCT from returned adequacy; no WF/adapter implication. -/
def DivergenceAdequate {k : Nat} (host : NativeHost k) (R : ImportFamilyNativeFinite.Policy k)
    (D : Fin k → NativeStore k → Prop) (hk : Bound k) (schedule : List (Fin k)) : Prop :=
  ∀ i remaining p s, ImportFamilyNativeFinite.History R hk schedule (i :: remaining) p s →
    (host i s [] .diverged ↔ D i s)
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces
