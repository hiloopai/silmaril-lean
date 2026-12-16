module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceLadder.Thms
public import Silmaril.SSA.RAModelBridge.Thms

/-! # Sail data requests at Neel Krishnaswami's concurrent SSA scheduler -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA

open Silmaril.X86.MemoryModel.Tso
open SSA.RAModelBridge (Scheduler Sig)

def value (b : Byte) : SSA.Val Nat := .num b.toNat

/-- A finite source heap containing exactly the mapped bytes as numbers. -/
def agrees (u : Mem) (w : SSA.Heap Nat) : Prop :=
  ∀ a, w.val a = (u a).map value

def mapped (w : SSA.Heap Nat) : XEvent Nat → Prop
  | .load _ a [_] | .store _ a [_] => a ∈ w.dom
  | _ => False

variable {X : Type} [SSA.Nom.Nominal Nat X]

abbrev Tree (X : Type) := SSA.Tree (SSA.thrSig Nat (Sig Nat)).R X

/-- Consume one actual pending tree node and apply its continuation to the
Sail reply. Memory feasibility is independent of this control language. -/
inductive Issue (root : Nat) : Scheduler Nat X → XEvent Nat → Scheduler Nat X → Prop
  | read {σ : Scheduler Nat X} {i : SSA.Thr Nat} {a : Nat} {b : Byte} {κ : SSA.Val Nat → Tree X} :
      σ.tree i = some (SSA.Tree.node ⟨.inl (.inl SSA.Std.SEOp.read), a⟩ κ) →
      Issue root σ (.load (SSA.Pool.tid root i) a [b]) (σ.setTree i (κ (value b)))
  | write {σ : Scheduler Nat X} {i : SSA.Thr Nat} {a : Nat} {b : Byte} {κ : PUnit → Tree X} :
      σ.tree i = some (SSA.Tree.node ⟨.inl (.inl SSA.Std.SEOp.write), (a, value b)⟩ κ) →
      Issue root σ (.store (SSA.Pool.tid root i) a [b]) (σ.setTree i (κ PUnit.unit))

/-- The data-only fragment of the scheduler as a typed Sail control graph. -/
def program (root : Nat) : Control.Program V2.X86.x86Interface Nat (Scheduler Nat X) where
  silent _ _ _ := False
  issue σ t c r τ := ∃ e, Control.Observes t c r e ∧ Issue root σ e τ

/-- Witness the memory transition with the actual SSA access and reply. -/
def access (m : SSA.RAModelBridge.Memory Nat) (e : XEvent Nat)
    (d : SSA.RAModelBridge.Memory Nat) : Prop :=
  match e with
  | .load t a [b] => SSA.RAModelBridge.Access m t (SSA.Std.readA a) ∅ (value b) d
  | .store t a [b] => SSA.RAModelBridge.Access m t (SSA.Std.writeA a (value b)) ∅ PUnit.unit d
  | _ => False

/-- A labelled witness for a turn without fresh names. -/
def turn (root : Nat) (c : SSA.RAModelBridge.Config Nat X) (e : XEvent Nat) (d : SSA.RAModelBridge.Config Nat X) : Prop :=
  Issue root c.pool e d.pool ∧ access c.mem e d.mem ∧ d.known = c.known

/-- Natural-number source addresses must fit an actual Sail x86 request. -/
def addressable : XEvent Nat → Prop
  | .load _ a _ | .store _ a _ => ∃ x : BitVec 64, x.toNat = a
  | _ => False

/-- An intrinsically sorted open source region. Return the reply at the
location parameter. -/
noncomputable def readRegion :
    SSA.Ref.CTm (SSA.Std.thr Nat) [SSA.Ty.base SSA.Std.SBase.loc]
      (.arr (.base SSA.Std.SBase.val)) .reg :=
  .op SSA.Std.SEOp.read (.var .z) (.app .stoup (.var .z))

def single (a : Nat) (b : Byte) : Mem := fun x => if x = a then some b else none

end Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA
