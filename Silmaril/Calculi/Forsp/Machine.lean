module

public import Silmaril.Calculi.Forsp.Defs

/-! # Executable Forsp machine

`dispatch` performs a local transition or yields a primitive request.
`resume` interprets the primitive's control action. The two drivers use
the same boundary for pure and effectful primitives.
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp

variable {S D P E K W : Type}

/-- A local step (possibly terminal) or an open primitive request.
The caller retains the store and continuation for `resume`. -/
inductive Dispatch (A : Carriers) where
  | transition (out : A.Result)
  | request (op : A.P) (rest : A.Value)

namespace Dispatch

variable {A B : Carriers}

/-- Transport both branches without interpreting the primitive. -/
def map (d : Dispatch A) (out : A.Result → B.Result) (op : A.P → B.P)
    (rest : A.Value → B.Value) : Dispatch B :=
  match d with
  | .transition u => .transition (out u)
  | .request p k => .request (op p) (rest k)

@[simp] theorem map_transition (out : A.Result → B.Result) (op : A.P → B.P)
    (rest : A.Value → B.Value) (u : A.Result) :
    map (.transition u) out op rest = .transition (out u) := rfl

@[simp] theorem map_request (out : A.Result → B.Result) (op : A.P → B.P)
    (rest : A.Value → B.Value) (p : A.P) (k : A.Value) :
    map (.request p k) out op rest = .request (op p) (rest k) := rfl

@[simp] theorem map_id (d : Dispatch A) : d.map id id id = d := by cases d <;> rfl

theorem map_comp {C : Carriers} (d : Dispatch A)
    (f : A.Result → B.Result) (g : A.P → B.P) (h : A.Value → B.Value)
    (f' : B.Result → C.Result) (g' : B.P → C.P) (h' : B.Value → C.Value) :
    (d.map f g h).map f' g' h' = d.map (f' ∘ f) (g' ∘ g) (h' ∘ h) := by
  cases d <;> rfl

/-- Adapter for clients with a sum-based interface. -/
def toSum : Dispatch A → A.Result ⊕ (A.P × A.Value)
  | .transition u => .inl u
  | .request p k => .inr (p, k)

def ofSum : A.Result ⊕ (A.P × A.Value) → Dispatch A
  | .inl u => .transition u
  | .inr (p, k) => .request p k

@[simp] theorem ofSum_toSum (d : Dispatch A) : ofSum d.toSum = d := by cases d <;> rfl

@[simp] theorem toSum_ofSum (x : A.Result ⊕ (A.P × A.Value)) :
    (ofSum (A := A) x).toSum = x := by cases x <;> rfl

end Dispatch

def resume (rest : Obj S D P) (k : List (Obj S D P × E))
    (reply : Action S D P × Store E K W) : Result S D P E K W :=
  let st := reply.2
  match reply.1 with
  | .next => .more ⟨.code rest, st, k⟩
  | .force v => .more ⟨.force v rest, st, k⟩
  | .compute body => .more ⟨.code body, st, (rest, st.env) :: k⟩
  | .fail e => .error e st

variable [DecidableEq S] [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]

def dispatch (rules : Rules S W) (c : Config S D P E K W) : Dispatch ⟨S, D, P, E, K, W⟩ :=
  let st := c.store
  let push (v rest : Obj S D P) :=
    Result.more ⟨.code rest, { st with stack := StackOps.push v st.stack }, c.kont⟩
  match c.ctrl with
  | .code .nil =>
    match c.kont with
    | [] => .transition (.done st)
    | (rest, env) :: k => .transition (.more ⟨.code rest, { st with env }, k⟩)
  | .code (.pair cmd rest _) =>
    match cmd with
    | .sym x =>
      if x = rules.quote then
        match rest with
        | .pair v tail _ => .transition (push v tail)
        | .nil => .transition (.error .missingQuote st)
        | _ => .transition (.error .improperCode st)
      else
        match EnvOps.lookup x st.env with
        | some v => .transition (.more ⟨.force v rest, st, c.kont⟩)
        | none => .transition (.error (.unbound x) st)
    | .nil | .pair .. =>
      let a := rules.alloc st.world
      let v := Obj.closure cmd (EnvOps.view st.env) a.1
      .transition (.more ⟨.code rest, ⟨st.env, StackOps.push v st.stack, a.2⟩, c.kont⟩)
    | _ => .transition (push cmd rest)
  | .code _ => .transition (.error .improperCode st)
  | .force (.closure body env _) rest =>
    .transition (.more ⟨.code body, { st with env := EnvOps.load env }, (rest, st.env) :: c.kont⟩)
  | .force (.prim p) rest => .request p rest
  | .force v rest => .transition (push v rest)

def step (rules : Rules S W) (h : Handler S D P E K W)
    (c : Config S D P E K W) : Result S D P E K W :=
  match dispatch rules c with
  | .transition r => r
  | .request p rest => resume rest c.kont (h p c.store)

/-- Fuel counts transitions, including returns and fault detection.
The result is final or an exact prefix of length `fuel`. -/
def run (rules : Rules S W) (h : Handler S D P E K W) :
    Nat → Config S D P E K W → Result S D P E K W
  | 0, c => .more c
  | n + 1, c =>
    match step rules h c with
    | .more c' => run rules h n c'
    | .done st => .done st
    | .error e st => .error e st

universe u

def stepM {m : Type → Type u} [Monad m] (rules : Rules S W) (h : HandlerM m S D P E K W)
    (c : Config S D P E K W) : m (Result S D P E K W) :=
  match dispatch rules c with
  | .transition r => pure r
  | .request p rest => h p c.store >>= fun reply => pure (resume rest c.kont reply)

variable {m : Type → Type} [Monad m]

def runM (rules : Rules S W) (h : HandlerM m S D P E K W) :
    Nat → Config S D P E K W → m (Result S D P E K W)
  | 0, c => pure (.more c)
  | n + 1, c => stepM rules h c >>= fun
    | .more c' => runM rules h n c'
    | .done st => pure (.done st)
    | .error e st => pure (.error e st)

/-- Use additional fuel only for suspended computations. -/
def continueM (rules : Rules S W) (h : HandlerM m S D P E K W)
    (fuel : Nat) : Result S D P E K W → m (Result S D P E K W)
  | .more c => runM rules h fuel c
  | r => pure r

end Silmaril.Calculi.Forsp
