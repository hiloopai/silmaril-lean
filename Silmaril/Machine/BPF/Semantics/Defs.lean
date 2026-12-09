module

public import Silmaril.Machine.BPF.Model.Defs
public import Silmaril.Machine.BPF.Classic.Defs
public import Silmaril.Machine.BPF.Extended.Defs
public import Silmaril.Machine.BPF.Verifier.Defs

/-! # BPF VM profiles and verifier domains -/

@[expose] public section

namespace Silmaril.Machine.BPF.Semantics

open Model

variable {P I B E R F H K σ T : Type}

/-- Supported programs satisfying a universal behavior requirement. -/
def domain (ok : B → Prop) (m : Profile P I B) : Verifier.Pred P :=
  fun p => m.supported p ∧ ∀ i b, m.allows p i b → ok b

/-- The most permissive specification imposing the requirement on accepted programs. -/
def specification (ok : B → Prop) (accept : Verifier.Pred P) : Profile P I B where
  supported := accept
  allows p _ b := accept p ∧ ok b
  within := And.left

def safePrograms (m : Profile P I (Run E R F)) : Verifier.Pred P :=
  domain (fun r => ¬ r.IsUB) m

/-! ## Classic BPF -/

def classicResult : Classic.Outcome → Option (Result Classic.Halt Empty)
  | .halt h => some (.returned h)
  | .ub _ => some .ub
  | .exhausted => none

/-- Labels are the PCs of continuing instructions. A final instruction is observed
through its outcome, including defined packet and zero-divisor drops. -/
def classicSystem (p : Classic.Program) (env : Classic.Env) :
    System Classic.State Nat Classic.Halt Empty where
  step s pc t := pc = s.pc ∧ Classic.step p env s = .next t
  final s r := classicResult (Classic.run p env 1 s) = some r

def classicProfile (support : Verifier.Pred Classic.Program) (input : I → Classic.Env) :
    Profile Classic.Program I (Run Nat Classic.Halt Empty) where
  supported := support
  allows p i r := support p ∧ (classicSystem p (input i)).Runs {} r
  within := And.left

/-! ## Extended BPF -/

def stopResult : Extended.Stop → Result Extended.Word Extended.Reject
  | .exit v => .returned v
  | .fault (.rejected e) => .faulted e
  | .fault (.ub _) => .ub

def extendedResult (why : Extended.Stop) (t : Extended.State σ) :
    Result (Extended.Word × Extended.World σ) Extended.Reject :=
  (stopResult why).map (fun v => (v, t.world)) id

abbrev Query (H K σ : Type) := Extended.Program H K × Extended.State σ
abbrev Answer (H K σ : Type) :=
  Option (Extended.Request H K σ × Extended.Reply σ) × Extended.StepResult σ
abbrev Tick (H K σ : Type) := Event (Query H K σ) (Answer H K σ)

/-- The local state includes a cached world. Every fetch replaces it with the
current shared world, including on a helper or kfunc call. -/
def refresh (s : Extended.State σ) (w : Extended.World σ) : Extended.State σ :=
  { s with world := w }

/-- The exact single-instruction result, with the external exchange if there was one. -/
def issue (cfg : Extended.Config) (p : Extended.Program H K) (d : Extended.Oracle H K σ)
    (s : Extended.State σ) : Answer H K σ :=
  match Extended.dispatch cfg p s with
  | .pure r => (none, r)
  | .call q => let a := d q; (some (q, a), Extended.resume s a)

def extendedEnv (cfg : Extended.Config) (env : Extended.Environment H K σ) :
    Env (Extended.World σ) (Query H K σ) (Answer H K σ) :=
  fun w q a w' => ∃ d, Extended.Admits cfg q.1 env d (refresh q.2 w) ∧
    a = issue cfg q.1 d (refresh q.2 w) ∧ w' = a.2.state.world

/-- The terminating instruction also takes one transition. A stopped local
cannot execute again. Its last instruction label retains the stop reason and state. -/
def extendedVM (support : Verifier.Pred (Extended.Program H K)) :
    VM (Extended.Program H K) (Extended.StepResult σ) (Query H K σ) (Answer H K σ)
      Extended.Word Extended.Reject where
  supported := support
  next p localState := match localState with
    | .next s => .request (p, s) Prod.snd
    | .stop why _ => .stop (stopResult why)

def packed (r : Extended.StepResult σ) : Extended.StepResult σ × Extended.World σ :=
  (r, r.state.world)

def extendedProfile (support : Verifier.Pred (Extended.Program H K)) (cfg : Extended.Config)
    (env : Extended.Environment H K σ) (input : I → Extended.State σ) :
    Profile (Extended.Program H K) I (Run (Tick H K σ) (Extended.Word × Extended.World σ) Extended.Reject) :=
  (extendedVM support).profile (extendedEnv cfg env) (fun _ i x => x = packed (.next (input i)))

/-- Raw shared-address-space profile. Memory (including stack addresses), packet
and host state are shared. Registers, PC and call metadata are local. -/
abbrev Threads (T σ : Type) := (T → Extended.StepResult σ) × Extended.World σ

def sharedProfile (support : Verifier.Pred (Extended.Program H K)) (cfg : Extended.Config)
    (env : Extended.Environment H K σ) (input : I → Threads T σ) :=
  (extendedVM support).concurrentProfile (extendedEnv cfg env) (fun _ i x => x = input i)

/-- Execute a scheduler decision. A stopped thread is disabled. The driver
is responsible for choosing a reply permitted by the external contract. -/
def turn [DecidableEq T] (cfg : Extended.Config) (ps : T → Extended.Program H K)
    (d : Extended.Oracle H K σ) (j : T) (x : Threads T σ) :
    Option (Tick H K σ × Threads T σ) :=
  match x.1 j with
  | .stop .. => none
  | .next s =>
    let a := issue cfg (ps j) d (refresh s x.2)
    some (some ((ps j, s), a), (fun k => if k = j then a.2 else x.1 k, a.2.state.world))

/-- Execute a finite schedule with a fixed oracle. Disabled choices abort. -/
def schedule [DecidableEq T] (cfg : Extended.Config) (ps : T → Extended.Program H K)
    (d : Extended.Oracle H K σ) : List T → Threads T σ →
      Option (List (T × Tick H K σ) × Threads T σ)
  | [], x => some ([], x)
  | j :: js, x => do
    let (e, y) ← turn cfg ps d j x
    let (es, z) ← schedule cfg ps d js y
    return ((j, e) :: es, z)

end Silmaril.Machine.BPF.Semantics
