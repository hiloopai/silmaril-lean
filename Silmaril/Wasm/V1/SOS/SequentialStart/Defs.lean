module
public import Silmaril.Wasm.V1.SOS.CallerPolicy.Thms

@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialStart
open Silmaril.Wasm.Execution.Core
abbrev NativeResult := HostTransport.NativeResult

def function : V1.Func := ⟨⟨0⟩, [], [.call ⟨0⟩, .call ⟨0⟩]⟩
def sourceModule : V1.Module := {CallerStart.sourceModule with funcs := [function]}
def prepared : V1.Execution.Prepared Unit :=
  {CallerStart.prepared HostTransport.nativeStore ⟨0⟩ with
    store := {HostTransport.nativeStore with funcs := HostTransport.nativeStore.funcs ++
      [.wasm ⟨[], []⟩ (CallerStart.instanceFor HostTransport.nativeStore ⟨0⟩) function]}}
def nativeWrap (s : V1.Execution.Store Unit) (code : List V1.Execution.Admin) : V1.Execution.Config Unit :=
  ⟨s, CallerStart.outer HostTransport.nativeStore ⟨0⟩,
    [.frame 0 (CallerStart.outer HostTransport.nativeStore ⟨0⟩) [.label 0 [] code]]⟩

def store : Store Unit := (prepared.store.mapCode V1.Func.toLime).toCore
def source := sourceModule.toLime.toCore
abbrev frame := CallerTransport.frame
def wrap (s : Store Unit) (code : List Admin) : Config Unit :=
  ⟨s, frame, [.frame 0 frame [.label 0 [] code]]⟩
def call : Admin := .plain (.call ⟨0⟩)
def invoke : List Admin := [.ref (.func 0), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]

/-- First raw nonempty replies are EXCLUDED, not presumed to block before call2. -/
structure Adequate (host : HostSemantics Unit) (F T : Store Unit → Prop)
    (G : Store Unit → NativeResult → Store Unit → Prop) (D₀ : Prop) (D₁ : Store Unit → Prop) : Prop where
  first : ∀ t r, host () store [] (.returned t r) ↔
    (F t ∧ r = Result.values []) ∨ (T t ∧ r = .trap)
  firstDiv : host () store [] .diverged ↔ D₀
  second : ∀ s, F s → ∀ t r, host () s [] (.returned t r) ↔ ∃ q, G s q t ∧ r = q.toCore
  secondDiv : ∀ s, F s → (host () s [] .diverged ↔ D₁ s)
  hostLookup : ∀ s, F s → s.funcs[0]? = some HostTransport.hostFunction
inductive Phase where
  | start | invoke | firstCall | firstHost
  | secondCall (s : Store Unit) | secondHost (s : Store Unit)
  | earlyTrap (t : Store Unit)
  | label (t : Store Unit) (r : NativeResult)
  | frame (t : Store Unit) (r : NativeResult)
  | done (t : Store Unit) (r : NativeResult)

def config : Phase → Config Unit
  | .start => ⟨store, frame, [.plain (.call ⟨1⟩)]⟩
  | .invoke => ⟨store, frame, [.ref (.func 1), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]⟩
  | .firstCall => wrap store [call, call]
  | .firstHost => wrap store (invoke ++ [call])
  | .secondCall s => wrap s [call]
  | .secondHost s => wrap s invoke
  | .earlyTrap t => wrap t [.trap, call]
  | .label t r => CallerPolicy.config (.label t r)
  | .frame t r => CallerPolicy.config (.frame t r)
  | .done t r => CallerPolicy.config (.done t r)

def rank : Phase → Nat
  | .start => 9 | .invoke => 8 | .firstCall => 7 | .firstHost => 6
  | .secondCall _ => 5 | .secondHost _ => 4 | .earlyTrap _ => 3
  | .label _ _ => 2 | .frame _ _ => 1 | .done _ _ => 0

def Returned (F T : Store Unit → Prop) (G : Store Unit → NativeResult → Store Unit → Prop)
    (t : Store Unit) (r : NativeResult) : Prop := (T t ∧ r = .trap) ∨ ∃ s, F s ∧ G s r t

def Admitted (F T : Store Unit → Prop) (G : Store Unit → NativeResult → Store Unit → Prop) : Phase → Prop
  | .secondCall s | .secondHost s => F s
  | .earlyTrap t => T t
  | .label t r | .frame t r => Returned F T G t r
  | .done t r => Returned F T G t r ∧ CallerStart.VoidResult r
  | _ => True

def Divergent (F : Store Unit → Prop) (D₀ : Prop) (D₁ : Store Unit → Prop) : Prop :=
  D₀ ∨ ∃ s, F s ∧ D₁ s
/-- Reverse adequacy of actual call outcomes, never an assumed native execution. -/
structure ReplySound (src : V1.Execution.HostSemantics Unit) (F T : Store Unit → Prop)
    (G : Store Unit → NativeResult → Store Unit → Prop) (D₀ : Prop) (D₁ : Store Unit → Prop) : Prop where
  trap : ∀ t, T t → ∃ n, src () prepared.store [] (.returned n .trap) ∧ CallerPolicy.StoreRel n t
  firstSuccess : ∀ s, F s → ∃ n,
    src () prepared.store [] (.returned n (.values [])) ∧ n.funcs[0]? = some (.host ⟨[], []⟩ ()) ∧
    CallerPolicy.StoreRel n s
  success : ∀ s t r, F s → G s r t → ∃ n m,
    src () prepared.store [] (.returned n (.values [])) ∧ n.funcs[0]? = some (.host ⟨[], []⟩ ()) ∧
    src () n [] (.returned m r) ∧ CallerPolicy.StoreRel n s ∧ CallerPolicy.StoreRel m t
  firstDiv : D₀ → src () prepared.store [] .diverged
  secondDiv : ∀ s, F s → D₁ s → ∃ n,
    src () prepared.store [] (.returned n (.values [])) ∧ n.funcs[0]? = some (.host ⟨[], []⟩ ()) ∧
    src () n [] .diverged ∧ CallerPolicy.StoreRel n s

/-- A changes the first reply's availability, E chooses early trap, B enables call2's reply. -/
def runtimeHost {Code : Type} (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics Code Unit := fun _ s args out => args = [] ∧ match out with
  | .returned t r => if s.globals.isEmpty then
      t = HostMutation.change s ∧ r = (if E then .trap else .values []) ∧ A
    else t = s ∧ r = q ∧ B
  | .diverged => if s.globals.isEmpty then D₀ else D₁

def coreHost (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) : HostSemantics Unit :=
  fun _ s args out => args = [] ∧ match out with
  | .returned t r => if s.globals.isEmpty then
      t = HostMutation.coreChange s ∧ r = (if E then .trap else .values []) ∧ A
    else t = s ∧ r = q.toCore ∧ B
  | .diverged => if s.globals.isEmpty then D₀ else D₁

def changed : Store Unit := HostMutation.coreChange store
def nativeChanged := HostMutation.change prepared.store

def firstSuccess (A : Prop) (E : Bool) (s : Store Unit) : Prop := A ∧ E = false ∧ s = changed
def firstTrap (A : Prop) (E : Bool) (t : Store Unit) : Prop := A ∧ E = true ∧ t = changed
def secondReply (B : Prop) (q : NativeResult) (s : Store Unit) (r : NativeResult) (t : Store Unit) : Prop :=
  B ∧ r = q ∧ t = s
end Silmaril.Wasm.V1.SOS.SequentialStart
