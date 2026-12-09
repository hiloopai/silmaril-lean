module

public import Std.Internal.Order.Basic

/-! # Verifier acceptance and finite inductive certificates -/

@[expose] public section

namespace Silmaril.Machine.BPF.Verifier

universe u v w
variable {P : Type u} {Q : Type v} {V : Type w}

/-- An extensional acceptance set. It need not admit an executable decision procedure. -/
abbrev Pred (P : Type u) := P → Prop

/-- The total Boolean interface of an executable verifier. -/
abbrev Checker (P : Type u) := P → Bool

abbrev accepts (check : Checker P) : Pred P := fun p => check p = true

def Included (a b : Pred P) : Prop := ∀ p, a p → b p

def Sound (check : Checker P) (spec : Pred P) : Prop := Included (accepts check) spec

def Complete (check : Checker P) (spec : Pred P) : Prop := Included spec (accepts check)

/-- Preorder on implementations, which may differ even when they accept the same inputs. -/
def Below (run : V → Checker P) (v w : V) : Prop := Sound (run v) (accepts (run w))

/-- Union and intersection of an arbitrary collection of acceptance sets. -/
def union (family : Pred (Pred P)) : Pred P := fun p => ∃ a, family a ∧ a p

def intersection (family : Pred (Pred P)) : Pred P := fun p => ∀ a, family a → a p

def consensus (checks : List (Checker P)) : Checker P := fun p => checks.all (· p)

def alternatives (checks : List (Checker P)) : Checker P := fun p => checks.any (· p)

/-- Compose a partial translation with a checker. Translation failure rejects. -/
def translated (decode : P → Option Q) (check : Checker Q) : Checker P :=
  fun p => (decode p).any check

/-! ## Safety of arbitrary small-step systems -/

/-- `good` must rule out local faults, including any stuck states the client deems invalid. -/
structure System (S : Type u) where
  initial : S → Prop
  step : S → S → Prop
  good : S → Prop

variable {S : Type u} {A : Type v}

inductive Reach (sys : System S) : S → Prop where
  | start {s} : sys.initial s → Reach sys s
  | next {s t} : Reach sys s → sys.step s t → Reach sys t

/-- Every reachable state meets the local obligation, even on an infinite execution. -/
def Safe (sys : System S) : Prop := ∀ s, Reach sys s → sys.good s

/-- `none` fails verification. `some []` certifies a good state with no successors. -/
abbrev Transfer (A : Type v) := A → Option (List A)

/-- The implementation obligations for a transfer on abstract states. -/
structure Models (sys : System S) (covers : A → S → Prop)
    (entry : A) (transfer : Transfer A) : Prop where
  start : ∀ s, sys.initial s → covers entry s
  localStep : ∀ a s successors, covers a s → transfer a = some successors →
    sys.good s ∧ ∀ t, sys.step s t → ∃ b ∈ successors, covers b t

/-- Check every explicit successor against the certificate, including back edges. -/
def closedAt [DecidableEq A] (transfer : Transfer A) (cert : List A) (a : A) : Bool :=
  match transfer a with
  | none => false
  | some successors => successors.all fun b => decide (b ∈ cert)

def checkCert [DecidableEq A] (entry : A) (transfer : Transfer A) (cert : List A) : Bool :=
  decide (entry ∈ cert) && cert.all (closedAt transfer cert)

/-- Optional stronger check. Every possible edge must strictly decrease the given rank. -/
def ranked (rank : A → Nat) (transfer : Transfer A) : Transfer A :=
  fun a => (transfer a).filter fun bs => bs.all fun b => decide (rank b < rank a)

/-- Accessibility for forward steps from all initial states. A stuck state is accessible. -/
def Terminates (sys : System S) : Prop :=
  ∀ s, sys.initial s → Acc (fun t s => sys.step s t) s

/-- Untrusted certificate producer. Fuel counts worklist removals, including duplicates.
Truncation and failed transfers leave a candidate which must still pass `checkCert`. -/
def explore [DecidableEq A] (transfer : Transfer A) : Nat → List A → List A → List A
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, a :: rest, seen =>
    if a ∈ seen then explore transfer n rest seen
    else explore transfer n ((transfer a).getD [] ++ rest) (a :: seen)

def verify [DecidableEq A] (entry : A) (transfer : Transfer A) (fuel : Nat) : Bool :=
  checkCert entry transfer (explore transfer fuel [entry] [])

/-! ## Decoded single-frame fragment

See `docs/projects/bpf/Verifier.md` for the entry profile and instruction conventions.
Only scalar doublewords can reside in memory. Pointer offsets are mathematical integers.
-/

namespace Fragment

abbrev Word := BitVec 64
abbrev Dst := Fin 10
abbrev Src := Fin 11

/-- One slot per instruction. Jump displacements count from the following slot. -/
inductive Insn where
  | movImm (dst : Dst) (imm : BitVec 32)
  | mov (dst : Dst) (src : Src)
  | addImm (dst : Dst) (imm : BitVec 32)
  | store (base : Src) (off : BitVec 16) (src : Src)
  | load (dst : Dst) (base : Src) (off : BitVec 16)
  | ja (off : BitVec 16)
  | jeqImm (src : Src) (imm : BitVec 32) (off : BitVec 16)
  | exit

abbrev Program := List Insn

def fetch (p : Program) (pc : Int) : Option Insn :=
  if pc < 0 then none else p[pc.toNat]?

/-- An aligned eight-byte access entirely within the 512-byte stack. -/
def slot (i : Int) : Bool := decide (-512 ≤ i ∧ i + 8 ≤ 0 ∧ i % 8 = 0)

def frameOffset (i : Int) : Bool := decide (-512 ≤ i ∧ i ≤ 0)

inductive Value where
  | unset
  | scalar (w : Word)
  | frame (offset : Int)
  | context

structure State where
  pc : Int
  regs : Nat → Value
  stack : Int → Option Word
  input : Word

def initial (input : Word) : State :=
  ⟨0, fun r => if r = 10 then .frame 0 else if r = 1 then .context else .unset,
    fun _ => none, input⟩

def State.write (s : State) (r : Dst) (v : Value) : State :=
  { s with pc := s.pc + 1, regs := fun i => if i = r.val then v else s.regs i }

def State.store (s : State) (i : Int) (w : Word) : State :=
  { s with pc := s.pc + 1, stack := fun j => if j = i then some w else s.stack j }

inductive Outcome where
  | fault
  | next (s : State)
  | halt (w : Word)

/-- Concrete local semantics, including the synthetic read-only context word. -/
def eval (s : State) : Insn → Outcome
  | .movImm dst imm => .next (s.write dst (.scalar (imm.signExtend 64)))
  | .mov dst src =>
    match s.regs src.val with
    | .unset => .fault
    | v => .next (s.write dst v)
  | .addImm dst imm =>
    match s.regs dst.val with
    | .scalar w => .next (s.write dst (.scalar (w + imm.signExtend 64)))
    | .frame x =>
      let i := x + imm.toInt
      if frameOffset i then .next (s.write dst (.frame i)) else .fault
    | _ => .fault
  | .store base off src =>
    match s.regs base.val, s.regs src.val with
    | .frame x, .scalar w =>
      let i := x + off.toInt
      if slot i then .next (s.store i w) else .fault
    | _, _ => .fault
  | .load dst base off =>
    match s.regs base.val with
    | .context =>
      if off = 0 then .next (s.write dst (.scalar s.input)) else .fault
    | .frame x =>
      let i := x + off.toInt
      match s.stack i with
      | none => .fault
      | some w => if slot i then .next (s.write dst (.scalar w)) else .fault
    | _ => .fault
  | .ja off => .next { s with pc := s.pc + 1 + off.toInt }
  | .jeqImm src imm off =>
    match s.regs src.val with
    | .scalar w =>
      if w = imm.signExtend 64 then .next { s with pc := s.pc + 1 + off.toInt }
      else .next { s with pc := s.pc + 1 }
    | _ => .fault
  | .exit =>
    match s.regs 0 with
    | .scalar w => .halt w
    | _ => .fault

def exec (p : Program) (s : State) : Outcome :=
  match fetch p s.pc with
  | none => .fault
  | some insn => eval s insn

def system (p : Program) : System State where
  initial s := ∃ input, s = initial input
  step s t := exec p s = .next t
  good s := exec p s ≠ .fault

/-! ## Abstract transfer -/

inductive Kind where
  | unset
  | scalar
  | frame (offset : Int)
  | context
  deriving DecidableEq

def Value.kind : Value → Kind
  | .unset => .unset
  | .scalar _ => .scalar
  | .frame x => .frame x
  | .context => .context

/-- R0–R9 have explicit kinds. R10 is immutable. Stack entries are initialized slot starts. -/
structure Shape where
  pc : Int
  regs : List Kind
  written : List Int
  deriving DecidableEq

def entry : Shape := ⟨0, .unset :: .context :: List.replicate 8 .unset, []⟩

def Shape.read (a : Shape) (i : Nat) : Kind :=
  if i = 10 then .frame 0 else a.regs[i]?.getD .unset

def Shape.write (a : Shape) (r : Dst) (k : Kind) : Shape :=
  { a with pc := a.pc + 1, regs := a.regs.set r.val k }

def Shape.store (a : Shape) (i : Int) : Shape :=
  { a with pc := a.pc + 1, written := if i ∈ a.written then a.written else i :: a.written }

/-- Every listed slot must already hold a word. No scalar values are tracked. -/
structure Covers (a : Shape) (s : State) : Prop where
  pc : a.pc = s.pc
  size : a.regs.length = 10
  regs : ∀ i, a.read i = (s.regs i).kind
  written : ∀ i ∈ a.written, ∃ w, s.stack i = some w

def analyze (a : Shape) : Insn → Option (List Shape)
  | .movImm dst _ => some [a.write dst .scalar]
  | .mov dst src =>
    match a.read src.val with
    | .unset => none
    | k => some [a.write dst k]
  | .addImm dst imm =>
    match a.read dst.val with
    | .scalar => some [a.write dst .scalar]
    | .frame x =>
      let i := x + imm.toInt
      if frameOffset i then some [a.write dst (.frame i)] else none
    | _ => none
  | .store base off src =>
    match a.read base.val, a.read src.val with
    | .frame x, .scalar =>
      let i := x + off.toInt
      if slot i then some [a.store i] else none
    | _, _ => none
  | .load dst base off =>
    match a.read base.val with
    | .context => if off = 0 then some [a.write dst .scalar] else none
    | .frame x =>
      let i := x + off.toInt
      if slot i ∧ i ∈ a.written then some [a.write dst .scalar] else none
    | _ => none
  | .ja off => some [{ a with pc := a.pc + 1 + off.toInt }]
  | .jeqImm src _ off =>
    match a.read src.val with
    | .scalar => some [{ a with pc := a.pc + 1 + off.toInt }, { a with pc := a.pc + 1 }]
    | _ => none
  | .exit =>
    match a.read 0 with
    | .scalar => some []
    | _ => none

def transfer (p : Program) : Transfer Shape :=
  fun a => (fetch p a.pc).bind (analyze a)

def check (fuel : Nat) : Checker Program := fun p => verify entry (transfer p) fuel

def checkRanked (fuel : Nat) (rank : Shape → Nat) : Checker Program :=
  fun p => verify entry (ranked rank (transfer p)) fuel

end Fragment
end Silmaril.Machine.BPF.Verifier
