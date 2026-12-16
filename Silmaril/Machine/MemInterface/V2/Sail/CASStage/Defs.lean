module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Thms
public import Silmaril.SSA.CASOutcomes.Thms

/-! Word observations in Neel Krishnaswami's *ssa-v2* atomic RA machine
(`notes/concurrent/ra/cas.md` §§1–2). The comparison with Sail is new. -/

@[expose] public section
namespace Silmaril.Machine.MemInterface.V2.Sail.CASStage

open Futex (Word)
open _root_.SSA (Val)
open _root_.SSA.RAV (Hist)

variable {A : Type}

/-- An unsigned word embeds without truncation or nominal support. -/
def encode (w : Word) : Val A := .num w.toNat

/-- The source returns unit on success and the observed value on mismatch. -/
def reply (expected old : Word) : Val A ⊕ PUnit.{1} :=
  if old = expected then .inr .unit else .inl (encode old)

variable [DecidableEq A] [Infinite A]

/-- Interpret one event at the nominal location paired with its word address.
Both one-way Sail exchanges target the same source action. -/
def Step (l : A) (c : AtomicWord.Cmd) (old : Word)
    (V : SSA.RA.View A) (m : SSA.RAV.Mem A) (U : SSA.RA.View A) (m' : SSA.RAV.Mem A) : Prop :=
  match c.op with
  | .cas w => SSA.CASOutcomes.Step l (encode w) (encode c.desired) V m (reply w old) U m'
  | .exchangeAcquire | .exchangeRelease =>
    (SSA.RAV.Atomic.mach A).ActStep ⟨.inr .xchg, ((l, encode c.desired), V)⟩ m ∅ (encode old, U) m'

/-- The shared word and the last value in the consecutive nominal history agree. -/
def Agrees (a : Futex.Addr) (l : A) (b : Silmaril.X86.MemoryModel.Tso.Mem)
    (m : SSA.RAV.Mem A) (h : Hist A) : Prop :=
  m.val l = some ⟨h⟩ ∧ h.Chain ∧ ∃ w, Futex.readWord b a = some w ∧ h.lastVal = encode w

/-- Local and published views for the source outcome reading the last message. -/
def LatestViews (l : A) (c : AtomicWord.Cmd) (old : Word)
    (V U : SSA.RA.View A) (h h' : Hist A) : Prop :=
  if c.succeeds old then U = SSA.RAV.Atomic.casVw l V h.last h.lastTs ∧ h'.lastVw = U
  else U = V ⊔ h.lastVw ∧ h'.lastVw = h.lastVw

end Silmaril.Machine.MemInterface.V2.Sail.CASStage
