module

public import Silmaril.Machine.MemInterface.V2.Sail.BlockModels.Thms
public import Silmaril.SSA.MemoryDialects.Thms

/-! # The shared whole-byte fragment of Sail and SSA memory dialects -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.DialectBridge

open Silmaril.SSA
open Silmaril.X86.MemoryModel.Tso

/-- Reuse the library's ordinary load/store/fence alphabet. -/
abbrev Cell := Event Nat Nat Byte
abbrev World := MemoryDialects.World Byte
abbrev FIFO := MemoryDialects.Buffered Byte

def sail : Cell → XEvent Nat
  | .load t a v => .load t a [v]
  | .store t a v => .store t a [v]
  | .fence t => .fence t

def ssa : Cell → MemoryDialects.Event Byte
  | .load t a v => .cell t a (.read v)
  | .store t a v => .cell t a (.write v)
  | .fence t => .sync t .fence

/-- The issuing thread is live. Ordinary addresses must be mapped and
designated non-atomic by the SSA world. -/
def ready (s : World) (e : Cell) : Prop :=
  (s.control.thread e.thread).live ∧ match e with
  | .load _ a _ | .store _ a _ => s.control.atomic a = false ∧ (s.heap a).isSome
  | .fence _ => True

/-- With no fences the two RA view updates agree in both directions. -/
def unfenced : Cell → Prop
  | .fence _ => False
  | _ => True

/-- FIFO order and store boundaries are preserved. -/
def entry (w : Nat × Byte) : Nat × List Byte := (w.1, [w.2])

def bytes (s : FIFO) : XState Nat :=
  ⟨s.shared.heap, fun t => (s.queue t).map entry⟩

def observations (b : RaceLadder.Model) (s : World) : MemoryDialects.Observations Byte World :=
  match b with
  | .sc => MemoryDialects.scObs s
  | .tso => MemoryDialects.tsoObs s
  | .ra => MemoryDialects.raObs s

def policy : RaceUB.Policy → MemoryDialects.RacePolicy
  | .writesOnly => .writes
  | .conflict => .conflicts

/-- The fence restriction is needed only for reflection of release/acquire. -/
def reflects (b : RaceLadder.Model) (es : List Cell) : Prop :=
  b = .ra → ∀ e ∈ es, unfenced e

variable {Q : Type} (P : Control.Program V2.X86.x86Interface Nat Q) (q : Q)

/-- Every possible control word, including any unserviced last offer, uses
the common alphabet and the fixed live, mapped ordinary fragment. -/
def covered (w : World) : Prop :=
  ∀ xs q', Visible.Runs P.schedule q xs q' →
    ∃ es : List Cell, es.map sail = xs ∧ ∀ e ∈ es, ready w e

/-- Receptiveness only at the triggering read. Control may branch afterwards. -/
def receptive : Prop :=
  ∀ (pre : List Cell) t a v q', Visible.Runs P.schedule q (pre.map sail ++ [.load t a [v]]) q' →
    ∀ b, ∃ d, Visible.Runs P.schedule q (pre.map sail ++ [.load t a [b]]) d

/-- Translated control prefixes with all replies retained. -/
def legal (xs : List (MemoryDialects.Event Byte)) : Prop :=
  ∃ (es : List Cell) (q' : Q), es.map ssa = xs ∧ Visible.Runs P.schedule q (es.map sail) q'

/-- The fault disjunct of SSA's whole-program `allows`, factored using
`checked_ub_iff`. There is no completion or drainage test on a bad prefix. -/
def bad (b : RaceLadder.Model) (p : RaceUB.Policy) (w : World) : Prop :=
  ∃ xs, legal P q xs ∧ (observations b w).feasible xs ∧ MemoryDialects.Race (policy p) xs

/-- Apply the existing SSA whole-program interface to each base. -/
def allows (b : RaceLadder.Model) (p : RaceUB.Policy) (w : World)
    (prefixes : List (MemoryDialects.Event Byte) → Prop) :=
  match b with
  | .sc => MemoryDialects.allows (MemoryDialects.sc Byte) (policy p) prefixes w
  | .tso => MemoryDialects.allows (MemoryDialects.tso Byte) (policy p) prefixes w.embed
  | .ra => MemoryDialects.allows (MemoryDialects.ra Byte) (policy p) prefixes
      (MemoryDialects.History.initial w)

/-- Two live workers, all ordinary bytes mapped and initially zero. -/
def workers : World :=
  ⟨Litmus.zeroMem, ⟨fun t => if t < 2 then .running else .unused,
    fun _ => .unused, fun _ => false⟩⟩

def fenced : List Cell := [.store 0 0 1, .fence 0, .fence 1, .load 1 0 0]

/-- Both workers run a one-binding LambdaSSA block, storing at address zero. -/
def writers (t : Nat) : BlockBridge.Cursor :=
  if t < 2 then
    ⟨.letStore V2.X86.writeAcc () 0 2 (.yield 0), (BlockBridge.SB.start false).env⟩
  else ⟨.yield 0, fun _ => .unit⟩

def writes : List Cell := [.store 0 0 1, .store 1 0 1]

end Silmaril.Machine.MemInterface.V2.Sail.DialectBridge
