module

public import Silmaril.Machine.BPF.Semantics.Defs
public import Silmaril.Machine.BPF.Safety.Defs

/-! # Extended BPF with per-invocation stacks -/

@[expose] public section

namespace Silmaril.Machine.BPF.Isolation

open Extended
open Semantics (Query Answer Tick Threads)

variable {H K σ T : Type}

/-- All reserved frames, including inactive ones. -/
def stack (i : Nat) : Prop :=
  frameBase 0 ≤ i ∧ i < frameBase 0 + maxFrames * frameSize

instance (i : Nat) : Decidable (stack i) := inferInstanceAs (Decidable (_ ∧ _))

/-- Keep only the reserved addresses from the first world. -/
def overlay (saved shared : World σ) : World σ :=
  { shared with memory := fun i => if stack i then saved.memory i else shared.memory i }

def view (s : State σ) (shared : World σ) : State σ :=
  Semantics.refresh s (overlay s.world shared)

/-- Execute against the selected thread's view. The step result saves its stack.
Commit the non-stack bytes, packet and host state. Shared stack slots stay inert. -/
def environment (cfg : Config) (env : Environment H K σ) :
    Model.Env (World σ) (Query H K σ) (Answer H K σ) :=
  fun w q a w' => ∃ d, Admits cfg q.1 env d (view q.2 w) ∧
    a = Semantics.issue cfg q.1 d (view q.2 w) ∧ w' = overlay w a.2.state.world

def start (w : World σ) (ctx : T → Word) : Threads T σ :=
  (fun j => .next (initial w (ctx j)), w)

def system (support : Verifier.Pred (Program H K)) (cfg : Config)
    (env : Environment H K σ) (ps : T → Program H K) :=
  (Semantics.extendedVM support).concurrent (environment cfg env) ps

/-- All incoming worlds and per-thread context addresses are possible inputs. -/
def profile (support : Verifier.Pred (Program H K)) (cfg : Config)
    (env : Environment H K σ) :=
  (Semantics.extendedVM support).concurrentProfile (environment cfg env)
    (fun _ (i : World σ × (T → Word)) x => x = start i.1 i.2)

/-- A semantic domain, independent of checker fuel or certificate representation. -/
def sequential (cfg : Config) (env : Environment H K σ) :=
  Semantics.extendedProfile Safety.FaultFree cfg env
    (fun i : World σ × Word => initial i.1 i.2)

def accepted (fuel : Nat) (ps : T → Program H K) : Prop :=
  ∀ j, Safety.check fuel (ps j) = true

/-- The one-thread observation keeps all ticks. Only the returned shared world
uses the original stack slots. The last tick still carries the private final state. -/
def sharedReturn (w : World σ) (v : Word × World σ) : Word × World σ :=
  (v.1, overlay w v.2)

/-- Use the existing runnable instruction scheduler on the selected view. -/
def turn [DecidableEq T] (cfg : Config) (ps : T → Program H K) (d : Oracle H K σ)
    (j : T) (x : Threads T σ) : Option (Tick H K σ × Threads T σ) := do
  let w := overlay (x.1 j).state.world x.2
  let (e, y) ← Semantics.turn cfg ps d j (x.1, w)
  return (e, (y.1, overlay x.2 y.2))

def schedule [DecidableEq T] (cfg : Config) (ps : T → Program H K) (d : Oracle H K σ) :
    List T → Threads T σ → Option (List (T × Tick H K σ) × Threads T σ)
  | [], x => some ([], x)
  | j :: js, x => do
    let (e, y) ← turn cfg ps d j x
    let (es, z) ← schedule cfg ps d js y
    return ((j, e) :: es, z)

end Silmaril.Machine.BPF.Isolation
