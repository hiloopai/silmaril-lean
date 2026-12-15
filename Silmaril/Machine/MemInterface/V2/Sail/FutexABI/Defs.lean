module

public import Silmaril.Machine.MemInterface.V2.Sail.Futex.Thms
public import Silmaril.SSA.Sail.Defs

/-!
# Untimed Linux x86-64 futex calls

See [README.md](README.md) for the supported profile, assumptions and pinned sources.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexABI

open Futex (Addr)
open Silmaril.X86.MemoryModel.Tso (Mem readMem)

/-- Syscall argument or raw return register. -/
abbrev Reg := BitVec 64

def nrFutex : Nat := 202

/-- Fix one mode for the lifetime of the queues. -/
inductive Mode where
  | processPrivate
  | shared
  deriving DecidableEq, Repr

inductive Op where
  | wait
  | wake
  deriving DecidableEq, Repr

def opcode : Mode → Op → Reg
  | .processPrivate, .wait => 128
  | .processPrivate, .wake => 129
  | .shared, .wait => 0
  | .shared, .wake => 1

/-- The ordinary four-argument shape. Extra, unused register arguments are immaterial. -/
def args (mode : Mode) (op : Op) (ptr val : Reg) : List Reg :=
  [ptr, opcode mode op, val, 0]

structure Request where
  op : Op
  addr : Addr
  val : Reg
  deriving DecidableEq, Repr

/-- Decode the syscall number and the ordered argument words of a process syscall.
`none` means outside the profile. Mapping permissions and kernel keys are separate obligations. -/
def decode (mode : Mode) (nr : Nat) : List Reg → Option Request
  | ptr :: code :: val :: rest =>
    if h : nr = nrFutex ∧ ptr.toNat % 4 = 0 ∧ ptr.toNat + 4 ≤ 2^64 then
      let a : Addr := ⟨ptr.toNat, h.2.1, h.2.2⟩
      if code = opcode mode .wait ∧ rest.head? = some 0 then some ⟨.wait, a, val⟩
      else if code = opcode mode .wake ∧ 0 < val.toNat ∧ val.toNat < 2^31 then
        some ⟨.wake, a, val⟩
      else none
    else none
  | _ => none

/-- The byte comparison in the multithreaded process syscall rules. -/
def lowBytes (v : Reg) : List (BitVec 8) :=
  (List.range 4).map fun i => (v >>> (8 * i)).setWidth 8

/-- Raw x86-64 return values, before any libc errno conversion. -/
def again : Reg := 0 - 11
def intr : Reg := 0 - 4

/-- The second command continues a blocked syscall. It is never a new syscall. -/
inductive Cmd where
  | sys (nr : Nat) (args : List Reg)
  | resume
  deriving DecidableEq, Repr

/-- `none` is internal to the scheduler. Only `some r` writes a return register. -/
def interface : Interface := ⟨Cmd, fun _ => Option Reg⟩

/-- Translate a request together with its response. Interruption and successful retry
have the same abstract response, so a deterministic reply map would lose information. -/
inductive Translates (mode : Mode) : Cmd → Option Reg → (c : Futex.Cmd) → Futex.Reply c → Prop
  | mismatch {nr xs a v} (h : decode mode nr xs = some ⟨.wait, a, v⟩) :
      Translates mode (.sys nr xs) (some again) (.wait a (v.setWidth 32)) .mismatch
  | park {nr xs a v} (h : decode mode nr xs = some ⟨.wait, a, v⟩) :
      Translates mode (.sys nr xs) none (.wait a (v.setWidth 32)) .pending
  | wake {nr xs a n} (h : decode mode nr xs = some ⟨.wake, a, n⟩) (k : Nat) :
      Translates mode (.sys nr xs) (some (BitVec.ofNat 64 k)) (.wake a n.toNat) k
  | resume {v} (h : v = 0 ∨ v = intr) : Translates mode .resume (some v) .resume ()

variable {K T S : Type}

/-- Kernel keys of live words are stable. Distinct live addresses must not alias.
Unmapped or otherwise excluded addresses can be left undefined. -/
def KeyUnique (key : Addr → Option K) : Prop :=
  ∀ {a b k}, key a = some k → key b = some k → a = b

/-- Compare kernel keys, independently of the virtual address saved on entry. -/
def Queued (key : Addr → Option K) (w : Futex.Slots T) (k : K) (u : T) : Prop :=
  ∃ b, w u = .pending b ∧ key b = some k

variable [DecidableEq T]

/-- Serialized Linux ABI contract on one shared snapshot. Wait compares four bytes.
Wake uses a list of distinct waiters on the kernel key and fills the count or
exhausts that queue. The event records the abstract observation of the step. -/
inductive Step (mode : Mode) (key : Addr → Option K) (m : Mem) (w : Futex.Slots T) (t : T) :
    Cmd → Option Reg → Futex.Event T → Futex.Slots T → Prop
  | mismatch {nr xs a v k bs} (h : decode mode nr xs = some ⟨.wait, a, v⟩)
      (idle : w t = .idle) (live : key a = some k)
      (read : readMem m a.val 4 = some bs) (ne : bs ≠ lowBytes v) :
      Step mode key m w t (.sys nr xs) (some again) (.wait t a (v.setWidth 32) .mismatch) w
  | park {nr xs a v k} (h : decode mode nr xs = some ⟨.wait, a, v⟩)
      (idle : w t = .idle) (live : key a = some k)
      (read : readMem m a.val 4 = some (lowBytes v)) :
      Step mode key m w t (.sys nr xs) none (.wait t a (v.setWidth 32) .pending)
        (Function.update w t (.pending a))
  | wake {nr xs a n k} (h : decode mode nr xs = some ⟨.wake, a, n⟩)
      (idle : w t = .idle) (live : key a = some k) (ws : List T)
      (pick : ws.Nodup ∧ ws.length ≤ n.toNat ∧ ∀ u ∈ ws, Queued key w k u)
      (full : ws.length = n.toNat ∨ ∀ u, Queued key w k u → u ∈ ws) :
      Step mode key m w t (.sys nr xs) (some (BitVec.ofNat 64 ws.length))
        (.wake t a n.toNat ws.length) (Futex.select w a ws.toFinset)
  | selected {a} (h : w t = .selected a) :
      Step mode key m w t .resume (some 0) (.resume t a .woken) (Function.update w t .idle)
  | spurious {a} (h : w t = .pending a) :
      Step mode key m w t .resume (some 0) (.resume t a .spurious) (Function.update w t .idle)
  | interrupted {a} (h : w t = .pending a) :
      Step mode key m w t .resume (some intr) (.resume t a .spurious) (Function.update w t .idle)

/-- Keep the original memory, buffers, views and any race metadata fixed. -/
def handler (mode : Mode) (key : Addr → Option K) (shared : S → Mem) :
    Control.Handler interface T (Futex.Event T) (S × Futex.Slots T) :=
  fun t d v e x y => Step mode key (shared x.1) x.2 t d v e y.2 ∧ y.1 = x.1

/-! ## Scheduling combined memory and syscall programs -/

open Control (Program Tick)
open Extension (sum Model Extended)

variable {I : Interface.{0, 0}} {E Q : Type}

/-- Memory requests and private steps are unchanged. For a futex response,
retain all control successors reachable with a corresponding concrete reply. -/
def translate (mode : Mode) (P : Program (sum I interface) T Q) :
    Program (sum I Futex.interface) T Q where
  silent := P.silent
  issue q t
    | .inl c, r, q' => P.issue q t (.inl c) r q'
    | .inr c, r, q' => ∃ d v, Translates mode d v c r ∧ P.issue q t (.inr d) v q'

/-- Use exactly the abstract model's memory gate and independent environment.
Only the extra commands and replies change. -/
def extend (M : Model I T E) (shared : M.State → Mem) (mode : Mode) (key : Addr → Option K) :
    Extended I interface T E (Futex.Event T) where
  base := (Futex.extend M shared).base
  extra := handler mode key shared

/-- Suspend private computation until resume, even if a program offers a silent step. -/
def run (M : Model I T E) (shared : M.State → Mem) (mode : Mode) (key : Addr → Option K)
    (P : Program (sum I interface) T Q) :
    Cslib.LTS (Q × (M.State × Futex.Slots T)) (Tick T (E ⊕ Futex.Event T)) where
  Tr x z y :=
    (P.run (extend M shared mode key).handle (extend M shared mode key).base.env).Tr x z y ∧
    match z with
    | .silent t => Futex.enabled t x.2
    | _ => True

/-! ## Local LambdaSSA replay -/

/-- Complete fragments of one thread's projected futex events. A pending
registration alone has no register result. A selected waiter always returns zero. -/
inductive Completed (t : T) : Request → List (Futex.Event T) → Reg → Prop
  | mismatch (a v) :
      Completed t ⟨.wait, a, v⟩ [.wait t a (v.setWidth 32) .mismatch] again
  | waited (a v why r) (ok : r = 0 ∨ (why = .spurious ∧ r = intr)) :
      Completed t ⟨.wait, a, v⟩ [.wait t a (v.setWidth 32) .pending, .resume t a why] r
  | wake (a n k) (bound : k ≤ n.toNat) :
      Completed t ⟨.wake, a, n⟩ [.wake t a n.toNat k] (BitVec.ofNat 64 k)

open Silmaril.Sail.BitVec (Atom Width w32 w64 word)
open Silmaril.Isotope.LambdaSSA

abbrev Val := Silmaril.Isotope.Value Atom

/-- Pass the address and a 32-bit comparison or wake operand. Return the raw register. -/
instance : HasTy Op (Ty Width) where
  src _ := .product (.base w64) (.base w32)
  trg _ := .base w64

def operand (mode : Mode) (op : Op) : Val → Option Request
  | .pair p v => do
      let ptr ← Silmaril.Sail.BitVec.readWord w64 p
      let val ← Silmaril.Sail.BitVec.readWord w32 v
      decode mode nrFutex (args mode op ptr (val.setWidth 64))
  | _ => none

/-- Consume a complete fragment. Global feasibility is a separate scheduler judgment. -/
def instr (mode : Mode) (t : T) (op : Op) (arg : Val) (es : List (Futex.Event T))
    (out : Val) (tail : List (Futex.Event T)) : Prop :=
  ∃ req taken ret, operand mode op arg = some req ∧ Completed t req taken ret ∧
    es = taken ++ tail ∧ out = word (w := w64) ret

def invoke (op : Op) : Tm Op := .op op (.pair (.var 0) (.var 1))

end Silmaril.Machine.MemInterface.V2.Sail.FutexABI
