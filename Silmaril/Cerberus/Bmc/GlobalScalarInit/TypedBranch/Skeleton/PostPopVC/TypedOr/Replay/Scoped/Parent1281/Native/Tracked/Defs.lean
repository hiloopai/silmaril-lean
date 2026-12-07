module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Tracked

open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.Smt.Uflia (SortCode)
open Bounds.Realization.Lower (ambient WireDecl symbolAt)
open Installed (scalar)

def trackerName : String := "x6e6567617465645f76637321313931"
def trackerTerm := scalar boolSort trackerName

def firstTerm := Replay.eqTerm pnviSort pointerTerm (pnviAllocatedTerm provenanceTerm addressTerm)
def secondTerm := Replay.eqTerm pnviSort aliasTerm pointerTerm

def fixedAt (rows : List TypedOr.Row) (i : Nat) : Option SE := do
  let .fixed t ← rows[i]? | none
  return t

def payloadRefs : List Nat := [7508,7511,7513,7516,7517,7519,7522,7524,7527,7528,7535,7542,
  7543,7550,7557,7558,7560,7563,7565,7568,7569]

def orderedPath (p : LinkedPacket) (root : Nat) : Bool :=
  (p.nodes[root]?.map (·.kids) == some [7506,7571]) &&
  (p.nodes[7571]?.map (·.kids) == some [7570]) &&
  (p.nodes[7570]?.map (·.kids) == some payloadRefs)

/-- Add the ordered installed queue and effective tracker to the two-slot cut.
The tracked implication and the effective activation are different inputs. -/
structure Attachment {r : Result} (q : Linked r) where
  bindings : Checked q
  slot : Bounds.Slot r.packet
  wrapperRef : slot.root = 7572
  path : orderedPath r.packet slot.root = true
  trackerRef : r.packet.tracker = 7506
  trackerName : slot.tracker.name = Tracked.trackerName
  tracker : WireDecl r.packet 0 Fin.elim0 (.bool : SortCode String)
  trackerHead : symbolAt r.packet Fin.elim0 .bool 7506 (constantKey boolSort Tracked.trackerName) = some tracker
  firstRow : fixedAt slot.priorRows 172 = some firstTerm
  secondRow : fixedAt slot.priorRows 173 = some secondTerm

def attach {r : Result} (q : Linked r) : Option (Attachment q) := do
  let b ← Native.check q
  let s ← Bounds.checkSlot r.packet
  match ht : symbolAt r.packet Fin.elim0 .bool 7506 (constantKey boolSort trackerName) with
  | none => none
  | some t =>
    if h : s.root = 7572 ∧ orderedPath r.packet s.root = true ∧ r.packet.tracker = 7506 ∧
        s.tracker.name = trackerName ∧ fixedAt s.priorRows 172 = some firstTerm ∧
        fixedAt s.priorRows 173 = some secondTerm then
      some ⟨b,s,h.1,h.2.1,h.2.2.1,h.2.2.2.1,t,ht,h.2.2.2.2.1,h.2.2.2.2.2⟩
    else none

def active {r : Result} {q : Linked r} (a : Attachment q) (M : UModel (ambient r.packet)) : Bool :=
  M.operation a.tracker (fun i => Fin.elim0 i)

/-- Evaluate the checked common terms in the ambient model. Other complete
sorted Boolean terms are interpreted by one shared, explicitly supplied
residual function, not by independent per-slot bits. -/
noncomputable def leaf {r : Result} {q : Linked r} (a : Attachment q) (M : UModel (ambient r.packet))
    (residual : SE → Bool) (t : SE) : Bool :=
  if t = firstTerm then M.eval (elaborated172 a.bindings)
  else if t = secondTerm then M.eval (elaborated173 a.bindings)
  else if t = trackerTerm then active a M else residual t

/-- Evaluate the exact tracked implication with Boolean connectives. Its 21
ordered items share the leaf interpretation with the restored queue. -/
noncomputable def value {r : Result} {q : Linked r} (a : Attachment q) (M : UModel (ambient r.packet))
    (residual : SE → Bool) (t : SE) : Bool :=
  if t = Bounds.wrapper a.slot.tracker.name a.slot.items then
    !active a M || !(a.slot.items.all (leaf a M residual))
  else leaf a M residual t

/-- Satisfaction of the captured installed rows **and** the effective
activation under this bounded interpretation. This is not a claim that the
interpretation agrees with every native operation in those rows. -/
noncomputable def Holds {r : Result} {q : Linked r} (a : Attachment q) (M : UModel (ambient r.packet))
    (residual : SE → Bool) : Prop := r.packet.packet.eval (value a M residual) = true

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Native.Tracked
