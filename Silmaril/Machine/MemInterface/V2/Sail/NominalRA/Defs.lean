module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms
public import Silmaril.SSA.Krishnaswami.Model.RAMachine.Thms

/-!
# Sail byte executions in Neel Krishnaswami's release/acquire machine

For a finite set of names, reserve a view cell per thread and a history
cell per address. Stores and loads are actual `SSA.raMachine` actions.
The finite table is fixed independently of the schedule and replies.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.NominalRA

open Silmaril.X86.MemoryModel.Tso

abbrev Name (T : Type) := Sum T Nat
abbrev Store (T : Type) := SSA.RA.Store (Name T) Byte
abbrev Hist (T : Type) := SSA.RA.Hist (Name T) Byte

variable {T : Type} [DecidableEq T]

/-- Address and thread names may be renamed. The payload contains no names. -/
scoped instance : SSA.Nom.Nominal (Name T) Byte := SSA.Nom.Nominal.discrete _ _

/-- Only individual one-byte accesses. There is no MFENCE action in the
upstream machine. Every accessed cell must have been reserved. -/
def allows (keys : Finset (Name T)) : XEvent T → Prop
  | .load t a [_] | .store t a [_] => .inl t ∈ keys ∧ .inr a ∈ keys
  | _ => False

def initialCell (m : Mem) : Name T → SSA.RA.Cell (Name T) Byte
  | .inl _ => .view .zero
  | .inr a => .hist (match m a with
      | none => .empty
      | some b => SSA.RA.Hist.empty.add 0 (b, .zero))

def initial (keys : Finset (Name T)) (m : Mem) : Store T where
  val n := if n ∈ keys then some (initialCell m n) else none
  fin := ⟨keys, by intro n h; by_contra hn; simp [hn] at h⟩

/-- Pull back a successful, non-allocating action of the actual nominal
machine. In particular the source result of a read must equal the Sail byte. -/
def action (w : Store T) (k : SSA.RA.RKind) (arg : SSA.RA.RArg (Name T) Byte k)
    (reply : SSA.RA.RRet (Name T) Byte k) (w' : Store T) : Prop :=
  ∃ outcomes, (SSA.raMachine (Name T) Byte).step ⟨k, arg⟩ w = some outcomes ∧
    SSA.Nom.Res.mk ∅ (reply, w') ∈ outcomes

def step (w : Store T) (e : XEvent T) (w' : Store T) : Prop :=
  match e with
  | .load t a [b] => action w .read (.inl t, .inr a) b w'
  | .store t a [b] => action w .write (.inl t, .inr a, b) () w'
  | _ => False

/-- The highest timestamp at each location, or an empty history for an
unmapped byte. Bytes outside the table retain the initial heap's value. -/
def observes (keys : Finset (Name T)) (m : Mem) (w : Store T) (u : Mem) : Prop :=
  ∀ a, if .inr a ∈ keys then
    ∃ H : Hist T, w.val (.inr a) = some (.hist H) ∧
      ((∀ k, H.msg k = none) ∧ u a = none ∨
        ∃ k, H.Last k ∧ (H.msg k).map Prod.fst = u a)
  else u a = m a

/-- Both view cells and both address histories for the two-thread example. -/
def sbKeys : Finset (Name Bool) := {.inl false, .inl true, .inr 0, .inr 1}

end Silmaril.Machine.MemInterface.V2.Sail.NominalRA
