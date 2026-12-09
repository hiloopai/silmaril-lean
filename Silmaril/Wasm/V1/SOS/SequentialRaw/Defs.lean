module
public import Silmaril.Wasm.V1.SOS.SequentialStart.Thms

/-! Raw first numeric replies in the actual two-call defined start. -/
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialRaw
open Silmaril.Wasm.Execution.Core
abbrev NativeResult := SequentialStart.NativeResult
abbrev Values := List Silmaril.Wasm.Execution.Runtime.Value
abbrev sourceModule := SequentialStart.sourceModule
abbrev prepared := SequentialStart.prepared
abbrev source := SequentialStart.source
abbrev store := SequentialStart.store
abbrev frame := SequentialStart.frame
abbrev wrap := SequentialStart.wrap
abbrev call := SequentialStart.call
abbrev invoke := SequentialStart.invoke
abbrev nativeWrap := SequentialStart.nativeWrap

def coreValues (p : Values) : List Val := p.map Silmaril.Wasm.Execution.Runtime.Value.toCore

def appendResult (p : Values) : NativeResult → NativeResult
  | .trap => .trap
  | .values q => .values (p ++ q)

/-- Exact target host outcomes at the first store and every allowed first post-store.
The second host receives no arguments: the first values are a context prefix. -/
structure Adequate (host : HostSemantics Unit) (F : Values → Store Unit → Prop) (T : Store Unit → Prop)
    (G : Store Unit → NativeResult → Store Unit → Prop) (D₀ : Prop) (D₁ : Store Unit → Prop) : Prop where
  first : ∀ t r, host () store [] (.returned t r) ↔
    (∃ p, F p t ∧ r = (.values p : NativeResult).toCore) ∨ (T t ∧ r = .trap)
  firstDiv : host () store [] .diverged ↔ D₀
  second : ∀ p s, F p s → ∀ t r,
    host () s [] (.returned t r) ↔ ∃ q, G s q t ∧ r = q.toCore
  secondDiv : ∀ p s, F p s → (host () s [] .diverged ↔ D₁ s)
  hostLookup : ∀ p s, F p s → s.funcs[0]? = some HostTransport.hostFunction

inductive Phase where
  | start | invoke | firstCall | firstHost
  | secondCall (p : Values) (s : Store Unit)
  | secondHost (p : Values) (s : Store Unit)
  | earlyTrap (t : Store Unit)
  | trap (remaining : List Val) (t : Store Unit)
  | label (t : Store Unit) (r : NativeResult)
  | frame (t : Store Unit) (r : NativeResult)
  | done (t : Store Unit) (r : NativeResult)

def config : Phase → Config Unit
  | .start => SequentialStart.config .start
  | .invoke => SequentialStart.config .invoke
  | .firstCall => SequentialStart.config .firstCall
  | .firstHost => SequentialStart.config .firstHost
  | .secondCall p s => wrap s (vals (coreValues p) ++ [call])
  | .secondHost p s => wrap s (vals (coreValues p) ++ invoke)
  | .earlyTrap t => SequentialStart.config (.earlyTrap t)
  | .trap w t => wrap t (vals w ++ [.trap])
  | .label t r => CallerPolicy.config (.label t r)
  | .frame t r => CallerPolicy.config (.frame t r)
  | .done t r => CallerPolicy.config (.done t r)

def Returned (F : Values → Store Unit → Prop) (T : Store Unit → Prop)
    (G : Store Unit → NativeResult → Store Unit → Prop) (t : Store Unit) (r : NativeResult) : Prop :=
  (T t ∧ r = .trap) ∨ ∃ p s q, F p s ∧ G s q t ∧ r = appendResult p q

def Admitted (F : Values → Store Unit → Prop) (T : Store Unit → Prop)
    (G : Store Unit → NativeResult → Store Unit → Prop) : Phase → Prop
  | .secondCall p s | .secondHost p s => F p s
  | .earlyTrap t => T t
  | .trap _ t => Returned F T G t .trap
  | .label t r | .frame t r => Returned F T G t r
  | .done t r => Returned F T G t r ∧ CallerStart.VoidResult r
  | _ => True

/-- Lexicographic rank: a host can create an arbitrarily long finite prefix. -/
def stage : Phase → Nat
  | .start => 9 | .invoke => 8 | .firstCall => 7 | .firstHost => 6
  | .secondCall _ _ => 5 | .secondHost _ _ => 4 | .earlyTrap _ => 3
  | .trap _ _ => 3 | .label _ _ => 2 | .frame _ _ => 1 | .done _ _ => 0

def residue : Phase → Nat
  | .trap w _ => w.length + 1
  | _ => 0

def Divergent (F : Values → Store Unit → Prop) (D₀ : Prop) (D₁ : Store Unit → Prop) : Prop :=
  D₀ ∨ ∃ p s, F p s ∧ D₁ s
/-- Consistent actual native call outcomes and erased stores, not assumed native executions. -/
structure ReplySound (src : V1.Execution.HostSemantics Unit) (F : Values → Store Unit → Prop) (T : Store Unit → Prop)
    (G : Store Unit → NativeResult → Store Unit → Prop) (D₀ : Prop) (D₁ : Store Unit → Prop) : Prop where
  trap : ∀ t, T t → ∃ n, src () prepared.store [] (.returned n .trap) ∧ CallerPolicy.StoreRel n t
  firstSuccess : ∀ p s, F p s → ∃ n,
    src () prepared.store [] (.returned n (.values p)) ∧ n.funcs[0]? = some (.host ⟨[], []⟩ ()) ∧ CallerPolicy.StoreRel n s
  success : ∀ p s t q, F p s → G s q t → ∃ n m,
    src () prepared.store [] (.returned n (.values p)) ∧ n.funcs[0]? = some (.host ⟨[], []⟩ ()) ∧
    src () n [] (.returned m q) ∧ CallerPolicy.StoreRel n s ∧ CallerPolicy.StoreRel m t
  firstDiv : D₀ → src () prepared.store [] .diverged
  secondDiv : ∀ p s, F p s → D₁ s → ∃ n,
    src () prepared.store [] (.returned n (.values p)) ∧ n.funcs[0]? = some (.host ⟨[], []⟩ ()) ∧
    src () n [] .diverged ∧ CallerPolicy.StoreRel n s

/-- Concrete host: first reply adds a global, second branches on the changed store. -/
def runtimeHost {Code : Type} (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) :
    Silmaril.Wasm.Execution.Runtime.HostSemantics Code Unit := fun _ s args out => args = [] ∧ match out with
  | .returned t r => if s.globals.isEmpty then
      t = HostMutation.change s ∧ r = (if E then .trap else .values p) ∧ A
    else t = s ∧ r = q ∧ B
  | .diverged => if s.globals.isEmpty then D₀ else D₁

def coreHost (p : Values) (A B : Prop) (E : Bool) (q : NativeResult) (D₀ D₁ : Prop) : HostSemantics Unit :=
  fun _ s args out => args = [] ∧ match out with
  | .returned t r => if s.globals.isEmpty then
      t = HostMutation.coreChange s ∧ r = (if E then .trap else .values (coreValues p)) ∧ A
    else t = s ∧ r = q.toCore ∧ B
  | .diverged => if s.globals.isEmpty then D₀ else D₁

abbrev changed := SequentialStart.changed
abbrev nativeChanged := SequentialStart.nativeChanged

def firstSuccess (p : Values) (A : Prop) (E : Bool) (v : Values) (s : Store Unit) : Prop :=
  A ∧ E = false ∧ v = p ∧ s = changed
abbrev firstTrap := SequentialStart.firstTrap
abbrev secondReply := SequentialStart.secondReply
end Silmaril.Wasm.V1.SOS.SequentialRaw
