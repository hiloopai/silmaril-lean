module

public import Silmaril.Computability.BusyBeaver.Composition.Defs
public import Silmaril.Computability.BusyBeaver.Composition.Compiler.Equality
import Mathlib.Data.Fintype.OfMap

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.Composition.Compiler

open Turing
section StackCompilation

variable {K Γ Λ σ : Type}

/-- List version of Mathlib's compiler label support for a TM2 statement. Occurrences may
repeat. Keeping those occurrences makes enumeration independent of syntax equality. -/
def stackLabels : TM2.Stmt (fun _ : K => Γ) Λ σ → List (TM2to1.Λ' K (fun _ => Γ) Λ σ) :=
  TM2to1.stmtStRec
    (fun k op next labels => .go k op next :: .ret next :: labels)
    (fun _ _ labels => labels)
    (fun _ _ _ yes no => yes ++ no)
    (fun _ => []) []

/-- List version of Mathlib's subterm closure for TM1. -/
def subterms : TM1.Stmt Γ Λ σ → List (TM1.Stmt Γ Λ σ)
  | s@(.move _ t) => s :: subterms t
  | s@(.write _ t) => s :: subterms t
  | s@(.load _ t) => s :: subterms t
  | s@(.branch _ t u) => s :: (subterms t ++ subterms u)
  | s => [s]

/-- Type of the single-tape stack compiler's alphabet. -/
abbrev Alphabet (A B : Type) := TM2to1.Γ' Stack (fun _ => A × B)

/-- Mathlib's compiled single-tape program before lowering its statements to TM0. -/
def tm1 {Q R A B : Type} [Inhabited A] [Inhabited B] (g : Gate)
    (m : Machine Q A) (n : Machine R B) :=
  TM2to1.tr (tm2 g m n)

/-- The Mathlib TM0 machine used before conversion to Busy Beaver instructions. -/
def tm0 {Q R A B : Type} [Inhabited Q] [Inhabited R] [Inhabited A] [Inhabited B] (g : Gate)
    (m : Machine Q A) (n : Machine R B) :=
  TM1to0.tr (tm1 g m n)

end StackCompilation

section Indexing

variable {X : Type} [Inhabited X]

/-- Index zero always decodes to the distinguished element. -/
def decode (xs : List X) (i : Fin (xs.length + 1)) : X := (default :: xs).get i

/-- Encode using the first occurrence. Missing values fall back to index zero. The
support proof for the compiler ensures that the fallback is unreachable for real entries. -/
def encode [DecidableEq X] (xs : List X) (x : X) : Fin (xs.length + 1) :=
  let i := (default :: xs).idxOf x
  if h : i < xs.length + 1 then ⟨i, h⟩ else 0

end Indexing

/-- Relabel the lookup function with the finite indices of its enumerated states and symbols. -/
def indexedMachine {Q A : Type} [Inhabited Q] [Inhabited A] [DecidableEq Q] [DecidableEq A]
    (m : Machine Q A) (states : List Q) (symbols : List A) :
    Machine (Fin (states.length + 1)) (Fin (symbols.length + 1)) :=
  ⟨fun q a => (m.transition (decode states q) (decode symbols a)).map fun i =>
    ⟨encode symbols i.write, i.move, encode states i.target⟩⟩

/-- Turn a typed control table into a dimension-indexed AST. The two lists enumerate
the states and symbols beyond the distinguished defaults. -/
def indexed {Q A : Type} [Inhabited Q] [Inhabited A] [DecidableEq Q] [DecidableEq A]
    (m : Machine Q A) (states : List Q) (symbols : List A) : Program :=
  ⟨states.length, symbols.length, indexedMachine m states symbols⟩

/-- Decode an indexed configuration, preserving its absolute head and pointwise tape. -/
def decodeConfig {Q A : Type} [Inhabited Q] [Inhabited A]
    (states : List Q) (symbols : List A) (c : Config (Fin (states.length + 1))
      (Fin (symbols.length + 1))) : Config Q A :=
  ⟨decode states c.state, c.head, c.tape.map ⟨decode symbols, rfl⟩⟩

/-- Control states for a blank-start Busy Beaver simulation of TM0. A `back` state completes a
stationary write by returning the head to the cell just written. -/
inductive Control (L : Type)
  | start
  | read (label : L)
  | back (label : L)
  deriving Inhabited, DecidableEq

/-- Write the stack-bottom marker on cell zero, then run the compiled TM0 machine.
A TM0 move uses one Busy Beaver step and a TM0 write uses two. -/
def blankMachine {L A : Type} [Inhabited L] [Inhabited A]
    (m : TM0.Machine A L) (marker : A) : Machine (Control L) A where
  transition
    | .start, _ => some ⟨marker, .right, .back default⟩
    | .back l, a => some ⟨a, .left, .read l⟩
    | .read l, a => (m l a).map fun
      | (k, .move d) => ⟨a, d, .read k⟩
      | (k, .write b) => ⟨b, .right, .back k⟩

/-- A TM0 configuration at a Busy Beaver instruction boundary, with its absolute head index. -/
def boundary {L A : Type} [Inhabited A] (c : TM0.Cfg A L) (head : Int) :
    Config (Control L) A :=
  ⟨.read c.q, head, c.Tape⟩

/-- Enumerate pairs with the left coordinate as the outer index. -/
def pairs {X Y : Type} (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

/-- The finite variable store used by the compiler. -/
def stores (q r a b : Nat) : List (Store (Fin q) (Fin r) (Fin a) (Fin b)) :=
  (pairs (none :: (pairs (List.finRange q) (List.finRange a)).map some)
         (none :: (pairs (List.finRange r) (List.finRange b)).map some)).map
    fun (l, r) => ⟨l, r⟩

/-- Build the four tracks in the order left-left, left-right, right-left, right-right. -/
def tracks {X : Type} (ll lr rl rr : X) : Stack → X
  | (false, false) => ll
  | (false, true) => lr
  | (true, false) => rl
  | (true, true) => rr

/-- Enumerate the stack compiler's alphabet, including the bottom-marker bit. -/
def symbols (a b : Nat) : List (Alphabet (Fin a) (Fin b)) :=
  let entries := none :: (pairs (List.finRange a) (List.finRange b)).map some
  (pairs [false, true] (pairs (pairs entries entries) (pairs entries entries))).map
    fun (mark, (ll, lr), (rl, rr)) => (mark, tracks ll lr rl rr)

abbrev BottomLabel (Q R A B : Type) :=
  TM2to1.Λ' Stack (fun _ => A × B) Unit (Store Q R A B)

/-- Enumerate the Mathlib TM0 support before adding the Busy Beaver start and return states. -/
def controlLabels {q r a b : Nat} (g : Gate) (m : Machine (Fin (q + 1)) (Fin (a + 1)))
    (n : Machine (Fin (r + 1)) (Fin (b + 1))) :
    List (TM1to0.Λ' (tm1 g m n)) :=
  let labels := TM2to1.Λ'.normal () :: stackLabels (tm2 g m n ())
  let statements := labels.flatMap fun l => subterms (tm1 g m n l)
  pairs (none :: statements.map some) (stores (q + 1) (r + 1) (a + 1) (b + 1))

/-- Enumerate the controls used by the blank-start Busy Beaver table. -/
def controls {L : Type} (ls : List L) : List (Control L) :=
  ls.flatMap fun l => [.read l, .back l]

/-- The stack-bottom marker needed by Mathlib's single-tape initialization. -/
def marker {A B : Type} : Alphabet A B := (true, fun _ => none)

/-- Follow exactly `steps` successful TM0 transitions, yielding `none` if an
undefined transition occurs during that prefix. -/
def tm0Run {L A : Type} [Inhabited L] [Inhabited A]
    (m : TM0.Machine A L) (steps : Nat) (start : TM0.Cfg A L) : Option (TM0.Cfg A L) :=
  (fun c : Option (TM0.Cfg A L) => c.bind (TM0.step m))^[steps] (some start)

/-- The compiler's TM0 machine reaches a terminal configuration after exactly `steps`
successful transitions from the tape initialized with its bottom marker. -/
def tm0HaltsIn {Q R A B : Type} [Inhabited Q] [Inhabited R] [Inhabited A] [Inhabited B] (g : Gate)
    (m : Machine Q A) (n : Machine R B) (steps : Nat) : Prop :=
  ∃ c, tm0Run (tm0 g m n) steps (TM0.init [marker]) = some c ∧
    TM0.step (tm0 g m n) c = none

instance storeFintype {Q R A B : Type} [Fintype Q] [Fintype R] [Fintype A] [Fintype B] :
    Fintype (Store Q R A B) :=
  Fintype.ofEquiv (Option (Q × A) × Option (R × B)) {
    toFun := fun (l, r) => ⟨l, r⟩
    invFun := fun s => (s.left, s.right)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

/-- Compare track symbols extensionally over the four stack indices. -/
def alphabetEq (A B : Type) [DecidableEq A] [DecidableEq B] :
    DecidableEq (Alphabet A B) := by
  change DecidableEq (Bool × (Stack → Option (A × B)))
  infer_instance

/-- Decide equality of compiler states using the finite tape alphabet and variable store. -/
def tm0LabelEq {Q R A B : Type} [Inhabited Q] [Inhabited R] [Inhabited A] [Inhabited B]
    [DecidableEq Q] [DecidableEq R] [DecidableEq A] [DecidableEq B]
    [Fintype Q] [Fintype R] [Fintype A] [Fintype B]
    (g : Gate) (m : Machine Q A) (n : Machine R B) :
    DecidableEq (TM1to0.Λ' (tm1 g m n)) :=
  letI : DecidableEq (Alphabet A B) := alphabetEq A B
  letI : DecidableEq (BottomLabel Q R A B) := labelEq
  letI : DecidableEq (TM1.Stmt (Alphabet A B) (BottomLabel Q R A B) (Store Q R A B)) :=
    tm1Eq
  fun p q =>
    decidable_of_iff (p.2 = q.2 ∧ p.1 = q.1) (by
      change _ ↔ (_ : Option (TM1.Stmt _ _ _) × Store Q R A B) = _
      exact ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩)

end Silmaril.Computability.BusyBeaver.Composition.Compiler

namespace Silmaril.Computability.BusyBeaver

open Composition Composition.Compiler Turing

/-- Compile a halting gate to a blank-start, single-tape indexed Busy Beaver program. -/
def Program.compose (g : Gate) (p q : Program) : Program :=
  letI := alphabetEq (Fin (p.maxSymbol + 1)) (Fin (q.maxSymbol + 1))
  letI := tm0LabelEq g p.machine q.machine
  indexed (blankMachine (tm0 g p.machine q.machine) marker)
    (controls (controlLabels g p.machine q.machine)) (symbols (p.maxSymbol + 1) (q.maxSymbol + 1))

/-- Halt when both source programs have halted on their respective blank tapes. -/
def Program.haltAnd (p q : Program) : Program := p.compose .both q

/-- Dovetail the source programs and halt when either halts on its blank tape. -/
def Program.haltOr (p q : Program) : Program := p.compose .either q

end Silmaril.Computability.BusyBeaver
