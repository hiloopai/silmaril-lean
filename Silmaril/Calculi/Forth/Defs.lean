module

/-!
# Abstract Forth

The alphabet separates literal data, dictionary names and primitive indices.
A dictionary is fixed during execution. Calls may be recursive, including
mutual recursion. The return stack contains continuations, never data.
-/

@[expose] public section

namespace Silmaril.Calculi.Forth

variable {A N P : Type}

/-- A branch consumes a flag and executes a one-word block calling the selected name. -/
inductive Word (A N P : Type) where
  | lit (atom : A)
  | call (name : N)
  | prim (op : P)
  | branch (yes no : N)
  deriving Repr, DecidableEq

abbrev Code (A N P : Type) := List (Word A N P)
abbrev Dictionary (A N P : Type) := N → Option (Code A N P)

inductive Fault where
  | unknown
  | underflow
  | invalidOperand
  deriving Repr, DecidableEq

/-- A terminal observation forgets the state at a fault. The stack top is the list head. -/
abbrev Outcome (A : Type) := Except Fault (List A)

structure Machine (A N P : Type) where
  dict : Dictionary A N P
  applyPrim : P → List A → Outcome A
  test : A → Bool

structure State (A N P : Type) where
  code : Code A N P
  stack : List A := []
  kont : List (Code A N P) := []
  deriving Repr, DecidableEq

inductive Move (A N P : Type) where
  | more (state : State A N P)
  | halt (result : Outcome A)
  deriving Repr

/-- One dispatch, return, or final halt. A call saves the rest of the caller's code. -/
def Machine.step (M : Machine A N P) : State A N P → Move A N P
  | ⟨[], s, []⟩ => .halt (.ok s)
  | ⟨[], s, k :: ks⟩ => .more ⟨k, s, ks⟩
  | ⟨.lit a :: ws, s, ks⟩ => .more ⟨ws, a :: s, ks⟩
  | ⟨.call n :: ws, s, ks⟩ =>
    match M.dict n with
    | none => .halt (.error .unknown)
    | some body => .more ⟨body, s, ws :: ks⟩
  | ⟨.prim p :: ws, s, ks⟩ =>
    match M.applyPrim p s with
    | .error e => .halt (.error e)
    | .ok t => .more ⟨ws, t, ks⟩
  | ⟨.branch _ _ :: _, [], _⟩ => .halt (.error .underflow)
  | ⟨.branch yes no :: ws, a :: s, ks⟩ =>
    .more ⟨[.call (if M.test a then yes else no)], s, ws :: ks⟩

/-- Finite evaluation, independent of any resource limit. Divergence has no outcome. -/
inductive Eval (M : Machine A N P) : State A N P → Outcome A → Prop where
  | halt {c r} : M.step c = .halt r → Eval M c r
  | more {c d r} : M.step c = .more d → Eval M d r → Eval M c r

/-- Each step costs one unit. Only exhaustion returns `none`. -/
def Machine.run (M : Machine A N P) : Nat → State A N P → Option (Outcome A)
  | 0, _ => none
  | n + 1, c =>
    match M.step c with
    | .halt r => some r
    | .more d => M.run n d

/-- The first binding of a name wins. An empty body is different from a missing name. -/
def lookup [DecidableEq N] {V : Type} (n : N) : List (N × V) → Option V
  | [] => none
  | (key, value) :: rest => if n = key then some value else lookup n rest

/-- These operations work on arbitrary cells, without inspecting their values. -/
inductive StackOp where
  | dup | drop | swap | over | rot | nip | tuck | twoDup | twoDrop
  deriving Repr, DecidableEq

def StackOp.apply {A : Type} : StackOp → List A → Outcome A
  | .dup, a :: s => .ok (a :: a :: s)
  | .drop, _ :: s => .ok s
  | .swap, a :: b :: s => .ok (b :: a :: s)
  | .over, a :: b :: s => .ok (b :: a :: b :: s)
  | .rot, a :: b :: c :: s => .ok (c :: a :: b :: s)
  | .nip, a :: _ :: s => .ok (a :: s)
  | .tuck, a :: b :: s => .ok (a :: b :: a :: s)
  | .twoDup, a :: b :: s => .ok (a :: b :: a :: b :: s)
  | .twoDrop, _ :: _ :: s => .ok s
  | _, _ => .error .underflow

end Silmaril.Calculi.Forth
