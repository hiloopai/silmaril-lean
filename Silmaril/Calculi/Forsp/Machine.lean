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

abbrev Dispatch (S D P E K W : Type) :=
  Sum (Result S D P E K W) (P × Obj S D P)

def resume (rest : Obj S D P) (k : List (Obj S D P × E))
    (reply : Action S D P × Store E K W) : Result S D P E K W :=
  let st := reply.2
  match reply.1 with
  | .next => .more ⟨.code rest, st, k⟩
  | .force v => .more ⟨.force v rest, st, k⟩
  | .compute body => .more ⟨.code body, st, (rest, st.env) :: k⟩
  | .fail e => .error e st

variable [DecidableEq S] [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]

def dispatch (rules : Rules S W) (c : Config S D P E K W) : Dispatch S D P E K W :=
  let st := c.store
  let push (v rest : Obj S D P) :=
    Result.more ⟨.code rest, { st with stack := StackOps.push v st.stack }, c.kont⟩
  match c.ctrl with
  | .code .nil =>
    match c.kont with
    | [] => .inl (.done st)
    | (rest, env) :: k => .inl (.more ⟨.code rest, { st with env }, k⟩)
  | .code (.pair cmd rest _) =>
    match cmd with
    | .sym x =>
      if x = rules.quote then
        match rest with
        | .pair v tail _ => .inl (push v tail)
        | .nil => .inl (.error .missingQuote st)
        | _ => .inl (.error .improperCode st)
      else
        match EnvOps.lookup x st.env with
        | some v => .inl (.more ⟨.force v rest, st, c.kont⟩)
        | none => .inl (.error (.unbound x) st)
    | .nil | .pair .. =>
      let a := rules.alloc st.world
      let v := Obj.closure cmd (EnvOps.view st.env) a.1
      .inl (.more ⟨.code rest, ⟨st.env, StackOps.push v st.stack, a.2⟩, c.kont⟩)
    | _ => .inl (push cmd rest)
  | .code _ => .inl (.error .improperCode st)
  | .force (.closure body env _) rest =>
    .inl (.more ⟨.code body, { st with env := EnvOps.load env }, (rest, st.env) :: c.kont⟩)
  | .force (.prim p) rest => .inr (p, rest)
  | .force v rest => .inl (push v rest)

def step (rules : Rules S W) (h : Handler S D P E K W)
    (c : Config S D P E K W) : Result S D P E K W :=
  match dispatch rules c with
  | .inl r => r
  | .inr (p, rest) => resume rest c.kont (h p c.store)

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

variable {m : Type → Type} [Monad m]

def stepM (rules : Rules S W) (h : HandlerM m S D P E K W)
    (c : Config S D P E K W) : m (Result S D P E K W) :=
  match dispatch rules c with
  | .inl r => pure r
  | .inr (p, rest) => h p c.store >>= fun reply => pure (resume rest c.kont reply)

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
