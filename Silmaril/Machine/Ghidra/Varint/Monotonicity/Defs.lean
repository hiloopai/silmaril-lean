module

public import Silmaril.Machine.Ghidra.Varint.Short.Calls

/-! Finite request programs over the two immutable SQLite p-code images. -/

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Monotonicity

open Codec (State Layout)
open Short (Call)

abbrev Reply := Except Codec.Fault (UInt64 × State)
abbrev Outcome := Except Codec.Fault (List UInt64 × State)
abbrev Domain := State → Layout → Prop
abbrev Relation (Y : Type) := State → Layout → Y → Prop
abbrev Machine (A : Type) := A → Relation Reply

/-- The implementation on the left allows fewer complete observations.
Both sides are compared on the same initial states and layouts. -/
def RefinesOn {Y : Type} (d : Domain) (impl spec : Relation Y) : Prop :=
  ∀ s l, d s l → ∀ y, impl s l y → spec s l y

/-- External choice is finite and nonempty. An empty sequence returns normally. -/
inductive Program (A : Type) where
  | skip
  | call (a : A)
  | choice (left right : Program A)
  | seq (first second : Program A)

/-- Sequencing hands the entire state to the next program. On any fault
the interface reports just the first diagnostic. -/
def sequence (p q : Relation Outcome) : Relation Outcome := fun s l y =>
  ∃ h, p s l h ∧
    match h with
    | .error e => y = .error e
    | .ok (ns, t) => ∃ k, q t l k ∧ y = k.map fun (ms, u) => (ns ++ ms, u)

def runs {A : Type} (step : Machine A) : Program A → Relation Outcome
  | .skip => fun s _ y => y = .ok ([], s)
  | .call a => fun s l y => ∃ h, step a s l h ∧ y = h.map fun (n, t) => ([n], t)
  | .choice p q => fun s l y => runs step p s l y ∨ runs step q s l y
  | .seq p q => sequence (runs step p) (runs step q)

def requests : Machine Call := fun c s l h => h = Short.callSpec c s l

def spec := runs requests

/-- Every possible reached call must be in scope, including after successful
writes on either branch. A fault has no successor. -/
def Admitted : Program Call → Domain
  | .skip => fun _ _ => True
  | .call c => c.allowed
  | .choice p q => fun s l => Admitted p s l ∧ Admitted q s l
  | .seq p q => fun s l => Admitted p s l ∧
      ∀ ns t, spec p s l (.ok (ns, t)) → Admitted q t l

def AdmittedOn (d : Domain) (p : Program Call) : Prop := ∀ s l, d s l → Admitted p s l

/-- Entry descriptors for the fixed images. Code is never part of caller RAM. -/
inductive Invocation where
  | length (x : UInt64)
  | codec (entry : Codec.Entry) (x : UInt64)

def lower : Call → Invocation
  | .length x => .length x
  | .put x => .codec .put x
  | .get => .codec .get 0

def compile : Program Call → Program Invocation
  | .skip => .skip
  | .call c => .call (lower c)
  | .choice p q => .choice (compile p) (compile q)
  | .seq p q => .seq (compile p) (compile q)

/-- The length wrapper has a proved sufficient budget. Each codec call
chooses its own fuel witness and checks the complete raw lift. -/
def pcode : Machine Invocation
  | .length x, s, _, h => ∃ n t, runLength x s = .ok (n, t) ∧ h = .ok (n, t)
  | .codec e x, s, l, h =>
    ∃ fuel, Codec.invokeChecked Codec.code e l x s fuel = h ∧ h ≠ .error .exhausted

def translated (p : Program Call) := runs pcode (compile p)

/-- A per-entry obligation for another interpreter at the same boundary. -/
def Exact (m : Machine Invocation) : Prop :=
  ∀ c s l, c.allowed s l → ∀ h, m (lower c) s l h ↔ h = Short.callSpec c s l

/-- External frames may be retained or inspected together with the initial
input and the complete result. Apply a lossy observer after sequencing. -/
def observe {F Y : Type} (view : F → State → Layout → Outcome → Y) (frame : F)
    (r : Relation Outcome) : Relation Y := fun s l y =>
  ∃ h, r s l h ∧ view frame s l h = y

/-- A concrete straight-line program, also useful as a branch of a choice. -/
def line : List Call → Program Call
  | [] => .skip
  | c :: cs => .seq (.call c) (line cs)

def mix (w x : UInt64) : Program Call := line [.length w, .put x, .get]

/-- Enough IMARKs for a reached call. The codec checks the layout first. -/
def limit : Call → Nat
  | .length _ => budget
  | .put _ => 12
  | .get => 16

def Finishes (i : Invocation) (s : State) (l : Layout) (fuel : Nat) (y : Reply) : Prop :=
  match i with
  | .length x => ∃ r, execute code fuel 0 { rdi := x.toNat } = .ok r ∧
      y = .ok ((r.rax % modulus 4).toUInt64, s)
  | .codec e x => Codec.invokeChecked Codec.code e l x s fuel = y ∧ y ≠ .error .exhausted

/-- Check both branches and all successors of the *translated* prefix. -/
def Terminates : Program Call → Domain
  | .skip => fun _ _ => True
  | .call c => fun s l => ∀ fuel, limit c ≤ fuel →
      Finishes (lower c) s l fuel (Short.callSpec c s l)
  | .choice p q => fun s l => Terminates p s l ∧ Terminates q s l
  | .seq p q => fun s l => Terminates p s l ∧
      ∀ ns t, translated p s l (.ok (ns, t)) → Terminates q t l

/-- The short profile writes at most two buffer bytes and eight result bytes. -/
def Outside (l : Layout) (addr : Nat) : Prop :=
  (addr < l.buffer ∨ l.buffer + 2 ≤ addr) ∧ (addr < l.result ∨ l.result + 8 ≤ addr)

/-- Include initialization bits and the original event prefix in the frame. -/
def Framed (l : Layout) (s t : State) : Prop :=
  s.base = t.base ∧ s.bytes.size = t.bytes.size ∧ s.events.toList <+: t.events.toList ∧
    ∀ i, Outside l (s.base + i) → s.bytes[i]? = t.bytes[i]?

end Silmaril.Machine.Ghidra.Varint.Monotonicity
