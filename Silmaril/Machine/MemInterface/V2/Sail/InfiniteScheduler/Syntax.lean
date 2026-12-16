module

public import Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler.Defs

/-! # A syntactic lock discipline for the uninstrumented SSA graph -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler

open RaceUB
open MixedScheduler (Site)
variable {X : Type} [SSA.Nom.Nominal Nat X]

/-- The same SSA nodes, typed requests and replies, without a permission test. -/
def raw (root : Nat) : Control.Program (Protocol.extended Nat) Nat (Site X) where
  silent q t r := MixedScheduler.Local root q t r
  issue q t cmd reply r := match cmd, reply with
    | .inl c, b => ∃ e, Control.Observes t c b e ∧ MixedScheduler.Issue root q (.mem e) r
    | .inr op, _ => MixedScheduler.Issue root q (.sync t op) r

abbrev RawState (X : Type) [SSA.Nom.Nominal Nat X] := Site X × Protocol.World Nat

def annotate (k : Nat) (q : RawState X) : MixedScheduler.State X :=
  ((q.1, MixedScheduler.ownerRights (fun _ => k) q.2), q.2)

noncomputable abbrev Sig := SSA.thrSig Nat (SSA.RAModelBridge.Sig Nat)

/-- These are the data nodes of the byte adapter. -/
def dataNode : Sig.Kind → Bool
  | .inl (.inl .read) | .inl (.inl .write) => true
  | _ => false

/-- Conservatively forget ownership at every other node, including both
branches of a fork. Only acquisition of the designated mutex establishes it. -/
def after (lock : Nat) (held : Bool) : (op : Sig.Kind) → Sig.Arg op → Bool
  | .inr .acquire, k => lock == k
  | .inl _, _ => held
  | _, _ => false

def depth (lock : Nat) : Nat → Bool → SchedulerRA.Tree X → Prop
  | 0, _, _ => True
  | n + 1, held, t => ∀ (a : Sig.Act) (f : Sig.R a → SchedulerRA.Tree X),
      t = SSA.Tree.node a f → (dataNode a.kind → held) ∧
        ∀ r, depth lock n (after lock held a.kind a.arg) (f r)

/-- Check the syntax at all finite depths, including all tentative replies. -/
def Protected (lock : Nat) (held : Bool) (t : SchedulerRA.Tree X) : Prop :=
  ∀ n, depth lock n held t

def Assigned (root lock : Nat) (w : Protocol.World Nat) (i : SSA.Thr Nat)
    (t : SchedulerRA.Tree X) : Prop :=
  ∃ held, Protected lock held t ∧ (held → w.owner lock = some (SSA.Pool.tid root i))

def Invariant (root lock : Nat) (q : RawState X) : Prop :=
  root ∈ q.1.known ∧ root ∉ q.1.pool.thr.dom ∧
    ∀ i t, q.1.pool.tree i = some t → Assigned root lock q.2 i t

end Silmaril.Machine.MemInterface.V2.Sail.InfiniteScheduler
