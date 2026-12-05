module

public import Silmaril.Cerberus.Bmc.CatSmt.Staged.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary

open Cat Silmaril.Logic.Smt
open FiniteGuarded (TermMatrix)
open FiniteGuarded.Staged (Block Names)

/-- The existing loader resolves every ordinary binding and constraint in its
own order. No SMT terms or names are built in this pass. -/
def preflight (p : Program) : Except Cat.Error Unit :=
  (p.checkWith (fun _ => ()) (fun _ _ => ())).map (fun _ => ())

/-- A total lookup for the second pass. `Compiled` records successful
preflight, and `preflight_correct` identifies these lookups with the
original resolved-reference semantics on accepted programs. -/
def readRef {α : Type} (bs : BindingsOf α) (fallback : α) (k : Name) : α := (bs.lookup k).getD fallback

inductive Instruction where
  | bind (b : Binding)
  | check (c : Constraint)

def instructions (p : Program) : List Instruction := p.bindings.map .bind ++ p.constraints.map .check

structure State (n : Nat) where
  context : Context
  refs : BindingsOf (TermMatrix n)

def State.start (Γ : List (String × Ty)) (n : Nat) : State n := ⟨Context.start Γ, []⟩

def State.ref {n : Nat} (s : State n) : Name → TermMatrix n := readRef s.refs (fun _ _ => .bool false)

def boolRef {n : Nat} (bs : Bindings n) : Name → Matrix n := readRef bs (fun _ _ => false)

def Instruction.pivots (n : Nat) : Instruction → List (Fin n)
  | .bind b => bindingPivots b.body
  | .check c => checkPivots n c.kind

def Instruction.input {n : Nat} (ι : Inputs n) (s : State n) : Instruction → TermMatrix n
  | .bind b => bindingInput ι s.ref b.body
  | .check c => checkInput ι s.ref c.body

def Instruction.value {n : Nat} (η : Env n) (bs : Bindings n) : Instruction → Matrix n
  | .bind b => bindingValue η (boolRef bs) b.body
  | .check c => checkValue η (boolRef bs) c.body

abbrev Step {n : Nat} (ι : Inputs n) (s : State n) (i : Instruction) :=
  Block s.context.decls (i.pivots n) (i.input ι s)

variable {n : Nat} {ι : Inputs n} {s : State n} {i : Instruction}

def advance (b : Step ι s i) : State n :=
  ⟨s.context.push b, match i with
    | .bind k => (k.name, bindingOutput b) :: s.refs
    | .check _ => s.refs⟩

def verdict (b : Step ι s i) : List Term :=
  match i with | .bind _ => [] | .check _ => [checkOutput b]

def boolAdvance (η : Env n) (bs : Bindings n) : Instruction → Bindings n
  | .bind k => (k.name, k.body.evalBinding η (boolRef bs)) :: bs
  | .check _ => bs

def boolVerdict (η : Env n) (bs : Bindings n) : Instruction → List Bool
  | .bind _ => []
  | .check c => [c.kind.test ((c.body.eval η (boolRef bs)).guard η.active)]

def ordered (η : Env n) (bs : Bindings n) : List Instruction → List Bool
  | [] => []
  | i :: is => boolVerdict η bs i ++ ordered η (boolAdvance η bs i) is

/-- Indexed by the source order and by each predecessor context. Dependencies
are references to earlier output terms, not expanded defining expressions. -/
inductive Trace (ι : Inputs n) : State n → List Instruction → Type
  | done (s : State n) : Trace ι s []
  | step {s i is} (b : Step ι s i) (tail : Trace ι (advance b) is) : Trace ι s (i :: is)

def Trace.final : {s : State n} → {is : List Instruction} → Trace ι s is → Context
  | _, _, .done s => s.context
  | _, _, .step _ tail => tail.final

def Trace.checks : {s : State n} → {is : List Instruction} → Trace ι s is → List Term
  | _, _, .done _ => []
  | _, _, .step b tail => verdict b ++ tail.checks

def Trace.extend (η : Env n) : {s : State n} → {is : List Instruction} → Bindings n → Model → Trace ι s is → Model
  | _, _, _, ρ, .done _ => ρ
  | _, _, bs, ρ, .step (i := i) b tail => tail.extend η (boolAdvance η bs i) (b.extend ρ (i.value η bs))

/-- The allocator is called only after preflight and in instruction order. -/
abbrev Allocator (n : Nat) := Nat → Names n

def numbered (prefixName : String) (j : Nat) : Names n := FiniteGuarded.Staged.indexedNames s!"{prefixName}_{j}"

def compileTrace (ι : Inputs n) (names : Allocator n) (j : Nat) (s : State n) :
    (is : List Instruction) → Option (Trace ι s is)
  | [] => some (.done s)
  | i :: tail => do
    let b ← FiniteGuarded.Staged.compile s.context.decls (i.pivots n) (i.input ι s) (names j)
    let rest ← compileTrace ι names (j + 1) (advance b) tail
    return .step b rest

inductive Error where
  | cat (err : Cat.Error)
  | freshness
  deriving DecidableEq, Repr

structure Compiled (p : Program) (Γ : List (String × Ty)) (ι : Inputs n) where
  resolves : preflight p = .ok ()
  trace : Trace ι (State.start Γ n) (instructions p)

def compile (p : Program) (Γ : List (String × Ty)) (ι : Inputs n) (names : Allocator n) :
    Except Error (Compiled p Γ ι) :=
  match h : preflight p with
  | .error e => .error (.cat e)
  | .ok () => match compileTrace ι names 0 (State.start Γ n) (instructions p) with
    | none => .error .freshness
    | some t => .ok ⟨h, t⟩

/-- The trace keeps definitions separate; assembly asserts the verdicts only here. -/
def Compiled.script {p : Program} {Γ : List (String × Ty)} (c : Compiled p Γ ι) : Script :=
  CatSmt.script c.trace.final.decls (c.trace.final.definitions ++ c.trace.checks)

end Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary
