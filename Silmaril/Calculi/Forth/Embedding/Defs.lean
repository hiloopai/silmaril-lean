module

public import Silmaril.Calculi.Forth.Concrete.Defs
public import Silmaril.Calculi.Forsp.Machine

/-!
# Compilation to Forsp

The target is the shared Forsp machine. The environment holds unforced
computation lists. Closing a body at entry lets even mutually recursive
definitions share a finite dictionary. Neither the handler nor the primitives
interpret dictionary calls or implement a Forth evaluation loop.
-/

@[expose] public section

namespace Silmaril.Calculi.Forth.Embedding

variable {A N P : Type}

/-- The disjoint tags protect the administrative names even when N is String. -/
inductive Symbol (N : Type) where
  | quote | enter | force | choose
  | name (n : N)
  deriving Repr, DecidableEq, BEq

inductive Op (P : Type) where
  | enter | force | choose
  | user (op : P)
  deriving Repr, BEq

abbrev Value (A N P : Type) := Forsp.Obj (Symbol N) A (Op P)
abbrev Store (A N P : Type) := Forsp.ListStore (Symbol N) A (Op P) Unit
abbrev Config (A N P : Type) := Forsp.ListConfig (Symbol N) A (Op P) Unit
abbrev Result (A N P : Type) := Forsp.ListResult (Symbol N) A (Op P) Unit
abbrev Entries (A N P : Type) := List (N × Code A N P)

def rules : Forsp.Rules (Symbol N) Unit := { quote := .quote }

def call (n : N) (rest : Value A N P) : Value A N P :=
  .pair (.sym (.name n)) (.pair (.sym .enter) rest)

def emit : Word A N P → Value A N P → Value A N P
  | .lit a, rest => .pair (.data a) rest
  | .call n, rest => call n rest
  | .prim p, rest => .pair (.prim (.user p)) (.pair (.sym .force) rest)
  | .branch y n, rest => .pair (call y .nil) (.pair (call n .nil) (.pair (.sym .choose) rest))

def encode (ws : Code A N P) : Value A N P := ws.foldr emit .nil

def cells (s : List A) : List (Value A N P) := s.map Forsp.Obj.data

def unpack : List (Value A N P) → Option (List A)
  | [] => some []
  | .data a :: s => (unpack s).map (a :: ·)
  | _ => none

def fault : Fault → Forsp.Fault (Symbol N)
  | .unknown => .primitive "unknown word"
  | .invalidOperand => .primitive "invalid operand"
  | .underflow => .underflow

/-- Only the primitive implementations and flag test are parameters. -/
structure Target (A N P : Type) where
  entries : Entries A N P
  op : P → List (Value A N P) → Outcome (Value A N P)
  test : A → Bool

namespace Target

def env (T : Target A N P) : Forsp.Env (Symbol N) A (Op P) :=
  (.enter, .prim .enter) :: (.force, .prim .force) :: (.choose, .prim .choose) ::
    T.entries.map fun (n, ws) => (.name n, encode ws)

def store (T : Target A N P) (s : List A) : Store A N P := ⟨T.env, cells s, ()⟩

def config (T : Target A N P) (c : State A N P) : Config A N P :=
  ⟨.code (encode c.code), T.store c.stack, c.kont.map fun ws => (encode ws, T.env)⟩

/-- Enter closes a raw computation in the ambient environment. Choose forces
one of two already closed blocks. The shared machine performs the actual call. -/
def handler (T : Target A N P) : Forsp.ListHandler (Symbol N) A (Op P) Unit
  | .enter, st =>
    match st.stack with
    | body :: s => (.force (.closure body st.env), { st with stack := s })
    | [] => (.fail .underflow, st)
  | .force, st =>
    match st.stack with
    | v :: s => (.force v, { st with stack := s })
    | [] => (.fail .underflow, st)
  | .choose, st =>
    match st.stack with
    | no :: yes :: .data a :: s => (.force (if T.test a then yes else no), { st with stack := s })
    | _ :: _ :: _ :: _ => (.fail (fault .invalidOperand), st)
    | _ => (.fail .underflow, st)
  | .user p, st =>
    match T.op p st.stack with
    | .ok s => (.next, { st with stack := s })
    | .error e => (.fail (fault e), st)

def run [DecidableEq N] (T : Target A N P) (n : Nat) (c : State A N P) : Result A N P :=
  Forsp.run rules T.handler n (T.config c)

/-- Success-only observation for comparing partial implementations. -/
def answer : Result A N P → Option (List A)
  | .done st => unpack st.stack
  | _ => none

/-- Local compatibility conditions. There is no hypothesis about executions
or the shape of the call graph. -/
structure Implements [DecidableEq N] (T : Target A N P) (M : Machine A N P) : Prop where
  dict : ∀ n, lookup n T.entries = M.dict n
  op : ∀ p s, T.op p (cells s) = (M.applyPrim p s).map cells
  test : T.test = M.test

/-- A default implementation for any primitive alphabet. -/
def lift (entries : Entries A N P) (M : Machine A N P) : Target A N P where
  entries := entries
  test := M.test
  op p vs := match unpack vs with
    | some s => (M.applyPrim p s).map cells
    | none => .error .invalidOperand

/-- Pure stack primitives can instead operate directly on arbitrary Forsp objects. -/
def stack (entries : Entries A N StackOp) (test : A → Bool) : Target A N StackOp :=
  ⟨entries, StackOp.apply, test⟩

/-- On success we compare the whole terminal store. On failure we compare
faults and discard the store, as in the source. -/
inductive Represents (T : Target A N P) : Outcome A → Result A N P → Prop where
  | ok (s) : Represents T (.ok s) (.done (T.store s))
  | fail (e st) : Represents T (.error e) (.error (fault e) st)
  | unbound (n st) : Represents T (.error .unknown) (.error (.unbound (.name n)) st)

end Target

def compile (p : Concrete.Program) : Target Int Nat Concrete.Prim :=
  Target.lift p.entries p.machine

end Silmaril.Calculi.Forth.Embedding
