module

public import Init

/-! # BPF execution models

Adapters choose the program and state representations, supported fragment, terminal
outcomes and environment contract. See `docs/projects/bpf/Model.md`.
-/

@[expose] public section

namespace Silmaril.Machine.BPF.Model

variable {P I B S E R F W Q A T S' E' R' F' : Type}

/-- A specified error is a fault. UB marks the end of the defined prefix. -/
inductive Result (R F : Type) where
  | returned (value : R)
  | faulted (error : F)
  | ub
  deriving DecidableEq, Repr

def Result.map (ret : R → R') (fault : F → F') : Result R F → Result R' F'
  | .returned r => .returned (ret r)
  | .faulted f => .faulted (fault f)
  | .ub => .ub

/-- One label per transition, including internal steps. -/
inductive Run (E R F : Type) where
  | finite (trace : List E) (result : Result R F)
  | diverges (trace : Nat → E)

def Run.map (label : E → E') (ret : R → R') (fault : F → F') :
    Run E R F → Run E' R' F'
  | .finite xs r => .finite (xs.map label) (r.map ret fault)
  | .diverges xs => .diverges (fun n => label (xs n))

def Run.IsUB : Run E R F → Prop
  | .finite _ .ub => True
  | _ => False

def Run.StartsWith (xs : List E) : Run E R F → Prop
  | .finite ys _ => xs.IsPrefix ys
  | .diverges ys => ∀ i (h : i < xs.length), ys i = xs[i]

/-- Optional UB erasure. Only defined continuations of the exact prefix survive. -/
def Erased (runs : Run E R F → Prop) (r : Run E R F) : Prop :=
  ¬ r.IsUB ∧ (runs r ∨ ∃ xs, runs (.finite xs .ub) ∧ r.StartsWith xs)

/-- Labeled small steps and designated stopping outcomes. -/
structure System (S E R F : Type) where
  step : S → E → S → Prop
  final : S → Result R F → Prop

inductive Path (m : System S E R F) : S → List E → S → Prop where
  | nil (s) : Path m s [] s
  | cons {s t u e es} : m.step s e t → Path m t es u → Path m s (e :: es) u

def System.Runs (m : System S E R F) (s : S) : Run E R F → Prop
  | .finite es r => ∃ t, Path m s es t ∧ m.final t r
  | .diverges es => ∃ path : Nat → S, path 0 = s ∧ ∀ n, m.step (path n) (es n) (path (n + 1))

/-- Every state can stop or take an actual transition. -/
def System.Progress (m : System S E R F) : Prop :=
  ∀ s, (∃ r, m.final s r) ∨ ∃ e t, m.step s e t

/-- A step-for-step simulation with explicit state and observation maps. -/
structure Simulation (src : System S E R F) (dst : System S' E' R' F')
    (state : S → S') (label : E → E') (ret : R → R') (fault : F → F') : Prop where
  step : ∀ {s e t}, src.step s e t → dst.step (state s) (label e) (state t)
  final : ∀ {s r}, src.final s r → dst.final (state s) (r.map ret fault)

/-- Extensional profiles record support separately from possible behaviors per input. -/
structure Profile (P I B : Type) where
  supported : P → Prop
  allows : P → I → B → Prop
  within : ∀ {p i b}, allows p i b → supported p

/-- Inputs can pin the initial world or parameterize a relation on initial states. -/
def denote (supported : P → Prop) (init : P → I → S → Prop)
    (system : P → System S E R F) : Profile P I (Run E R F) where
  supported := supported
  allows p i r := supported p ∧ ∃ s, init p i s ∧ (system p).Runs s r
  within := And.left

namespace Profile

/-- Direct image into a common observation type, e.g. hiding VM-specific state. -/
def observe {O : Type} (m : Profile P I B) (obs : B → O) : Profile P I O where
  supported := m.supported
  allows p i o := ∃ b, m.allows p i b ∧ obs b = o
  within h := let ⟨_, hb, _⟩ := h; m.within hb

/-- Implementation covers the specification's domain and adds no behavior there. -/
def Refines (impl spec : Profile P I B) : Prop :=
  ∀ p, spec.supported p → impl.supported p ∧
    ∀ i b, impl.allows p i b → spec.allows p i b

/-- Least upper bound in the refinement order. All members must support the program. -/
def sup (family : Profile P I B → Prop) : Profile P I B where
  supported p := ∀ m, family m → m.supported p
  allows p i b := (∀ m, family m → m.supported p) ∧ ∃ m, family m ∧ m.allows p i b
  within := And.left

/-- Greatest lower bound. Only members supporting the program constrain it. -/
def inf (family : Profile P I B → Prop) : Profile P I B where
  supported p := ∃ m, family m ∧ m.supported p
  allows p i b := (∃ m, family m ∧ m.supported p) ∧
    ∀ m, family m → m.supported p → m.allows p i b
  within := And.left

def NonemptyOn (m : Profile P I B) (p : P) : Prop :=
  ∀ i, ∃ b, m.allows p i b

def Safe (m : Profile P I (Run E R F)) (p : P) : Prop :=
  ∀ i r, m.allows p i r → ¬ r.IsUB

/-- Verifier acceptance is supplied independently. Soundness here concerns support and UB. -/
def Sound (accept : P → Prop) (m : Profile P I (Run E R F)) : Prop :=
  ∀ p, accept p → m.supported p ∧ m.Safe p

end Profile

/-- One local instruction or microstep. A request resumes with the environment's answer. -/
inductive Action (S Q A R F : Type) where
  | internal (next : S)
  | request (query : Q) (resume : A → S)
  | stop (result : Result R F)

structure VM (P S Q A R F : Type) where
  supported : P → Prop
  next : P → S → Action S Q A R F

/-- An atomic interaction can admit zero, one or several (answer, world) pairs. -/
abbrev Env (W Q A : Type) := W → Q → A → W → Prop

def Env.Total (env : Env W Q A) : Prop := ∀ w q, ∃ a w', env w q a w'

/-- Internal steps use `none`. Exchange labels retain both request and answer. -/
abbrev Event (Q A : Type) := Option (Q × A)

namespace VM

variable (vm : VM P S Q A R F) (env : Env W Q A)

def single (p : P) : System (S × W) (Event Q A) (R × W) F where
  step x e y := match vm.next p x.1 with
    | .internal s => e = none ∧ y = (s, x.2)
    | .request q k => ∃ a, env x.2 q a y.2 ∧ e = some (q, a) ∧ y.1 = k a
    | .stop _ => False
  final x r := ∃ o, vm.next p x.1 = .stop o ∧ r = o.map (fun v => (v, x.2)) id

def profile (init : P → I → S × W → Prop) : Profile P I (Run (Event Q A) (R × W) F) :=
  denote vm.supported init (vm.single env)

/-- A scheduler selects one local state. All other locals stay fixed and all see the
same world. Success collects every local return. A selected fault or UB ends the run. -/
def concurrent (ps : T → P) :
    System ((T → S) × W) (T × Event Q A) ((T → R) × W) (T × F) where
  step x e y :=
    (vm.single env (ps e.1)).step (x.1 e.1, x.2) e.2 (y.1 e.1, y.2) ∧
      ∀ j, j ≠ e.1 → y.1 j = x.1 j
  final x r := match r with
    | .returned v => v.2 = x.2 ∧ ∀ j, vm.next (ps j) (x.1 j) = .stop (.returned (v.1 j))
    | .faulted f => vm.next (ps f.1) (x.1 f.1) = .stop (.faulted f.2)
    | .ub => ∃ j, vm.next (ps j) (x.1 j) = .stop .ub

def concurrentProfile (init : (T → P) → I → (T → S) × W → Prop) :
    Profile (T → P) I (Run (T × Event Q A) ((T → R) × W) (T × F)) :=
  denote (fun ps => ∀ j, vm.supported (ps j)) init (vm.concurrent env)

end VM

/-- Represent a single local value and the world as a one-thread configuration. -/
def singleton (x : S × W) : (Unit → S) × W := (fun _ => x.1, x.2)

def project (x : (Unit → S) × W) : S × W := (x.1 (), x.2)

def tag (e : E) : Unit × E := ((), e)

end Silmaril.Machine.BPF.Model
