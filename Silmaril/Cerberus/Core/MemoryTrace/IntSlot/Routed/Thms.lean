module

public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Defs
import Silmaril.Proofs.Cerberus.Core.MemoryTrace.Routed

@[expose] public section

namespace Silmaril.Cerberus.Core.MemoryTrace.IntSlot

open Dynamics Interleave
open Mem.Concrete hiding State

variable {file : Program} {labels : Labels} {id addr old : Int} {op : Op} {s t u : State}

theorem Routed.footprints (h : Routed file labels id addr op old s t) :
    InitializedInt.Holds s.memory id addr old ∧ InitializedInt.Holds t.memory id addr (op.next old) := by
  induction h with
  | primitive before _ after => exact ⟨before,after⟩
  | commit _ _ ih => exact ih

theorem LinkedStep.local (h : LinkedStep file labels id addr op old s t) :
    Local file labels false s [op.label] t := linkedLocalProof h

theorem LinkedStep.pre (front : Local file labels false s [] t) (h : LinkedStep file labels id addr op old t u) :
    LinkedStep file labels id addr op old s u := by
  obtain ⟨_,_,before,step,after⟩ := h.split
  exact ⟨_,_,front.trans before,step,after⟩

theorem LinkedStep.post (h : LinkedStep file labels id addr op old s t) (back : Local file labels false t [] u) :
    LinkedStep file labels id addr op old s u := by
  obtain ⟨_,_,before,step,after⟩ := h.split
  exact ⟨_,_,before,step,after.trans back⟩

theorem LinkedStep.drive {ts : List (Nat × (Control × List Frame))} {i : Nat} (hp : Pending ts i)
    {done : List (Nat × (Val × List Access))} {k : List Frame} (flag : taskFlag false k ts = false)
    {v : Val} {ks : List Frame} {m : Mem.Concrete.State} {xs : List Access}
    (h : LinkedStep file labels id addr op old s ⟨.value v,ks,m⟩) (finished : annotationsOnly ks = some xs) :
    LinkedStep file labels id addr op old
      ⟨.interleave done (ts ++ [(i,s.control,s.stack)]),k,s.memory⟩ ⟨.interleave ((i,v,xs) :: done) ts,k,m⟩ :=
  driveLinkedProof hp flag h finished

/-- Fold a singleton typed plan's silent handoffs into its actual link. -/
theorem RoutedPlan.singletonLink (h : RoutedPlan file labels id addr s old [op] t) :
    LinkedStep file labels id addr op old s t := singletonLinkProof h rfl

theorem RoutedPlan.append {left right : List Op} (a : RoutedPlan file labels id addr s old left t)
    (b : RoutedPlan file labels id addr t (finalValue old left) right u) :
    RoutedPlan file labels id addr s old (left ++ right) u := appendRoutedProof a b

theorem RoutedPlan.entrySlot {ops : List Op} (h : RoutedPlan file labels id addr s old ops t) :
    InitializedInt.Holds s.memory id addr old := firstFootprintProof h

theorem RoutedPlan.endSlot {ops : List Op} (h : RoutedPlan file labels id addr s old ops t) :
    InitializedInt.Holds t.memory id addr (finalValue old ops) := endFootprintProof h

theorem RoutedPlan.replay {ops : List Op} (h : RoutedPlan file labels id addr s old ops t) :
    RoutedReplay file labels id addr s old ops (readValues old ops) t (finalValue old ops) ∧
    Run file labels s (ops.map Op.label) t ∧ InitializedInt.Holds t.memory id addr (finalValue old ops) :=
  replayRoutedProof h

end Silmaril.Cerberus.Core.MemoryTrace.IntSlot
