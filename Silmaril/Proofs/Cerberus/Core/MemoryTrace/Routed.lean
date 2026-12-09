module

public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Defs
import Silmaril.Cerberus.Core.MemoryTrace.Thms

public section

namespace Silmaril.Cerberus.Core.MemoryTrace.IntSlot

open Dynamics Interleave
open Mem.Concrete hiding State

variable {file : Program} {labels : Labels} {id addr old : Int} {op : Op} {s t u : State}

theorem routedStepProof (h : Routed file labels id addr op old s t) : Step file labels false s (some op.label) t := by
  cases h with
  | primitive _ step _ => exact step
  | commit _ _ => exact .memory (requestAux_commitMemory file labels _ _ _ _ _ false)

theorem linkedLocalProof (h : LinkedStep file labels id addr op old s t) : Local file labels false s [op.label] t := by
  obtain ⟨_,_,before,step,after⟩ := h.split
  exact (before.tail (routedStepProof step)).thenSilent after

private theorem incomplete (h : Routed file labels id addr op old s t) : Unfinished s := by
  cases h with
  | primitive _ _ _ => cases op <;> intro v hv <;> cases hv
  | commit _ _ => intro v hv; cases hv

private theorem driveSilent {ts : List (Nat × (Control × List Frame))} {i : Nat} (hp : Pending ts i)
    {done : List (Nat × (Val × List Access))} {k : List Frame} (flag : taskFlag false k ts = false)
    (run : Local file labels false s [] t) (notFinished : Unfinished t) :
    Local file labels false ⟨.interleave done (ts ++ [(i,s.control,s.stack)]),k,s.memory⟩ []
      ⟨.interleave done (ts ++ [(i,t.control,t.stack)]),k,t.memory⟩ := by
  have loop {s t : State} {ev : List String} (run : Local file labels false s ev t)
      (silent : ev = []) (notFinished : Unfinished t) :
      Local file labels false ⟨.interleave done (ts ++ [(i,s.control,s.stack)]),k,s.memory⟩ []
        ⟨.interleave done (ts ++ [(i,t.control,t.stack)]),k,t.memory⟩ := by
    induction run with
    | refl => exact .refl
    | head step rest ih =>
      rename_i s u _ name ev
      have unfinished : Unfinished s := by
        rcases unfinished_or_finished s with h | ⟨v,xs,hc,hk⟩
        · exact h
        · obtain ⟨c,frames,m⟩ := s
          change c = .value v at hc
          subst c
          obtain ⟨hv,ha,_⟩ := finished_reaches file labels hk (Local.head step rest).forget
          cases (notFinished v hv).symm.trans ha
      have go : Local file labels false ⟨.interleave done (ts ++ [(i,s.control,s.stack)]),k,s.memory⟩ []
          ⟨.interleave done (ts ++ [(i,u.control,u.stack)]),k,u.memory⟩ := by
        cases step with
        | next hr hc =>
          exact .single (.choose (requestAux_drive_next file labels hp _ done _ _ _ _ k false unfinished
            (flag.symm ▸ hr) hc) (plain_interleave _ _))
        | choose hr hc =>
          exact .single (.choose (requestAux_drive_choose file labels hp _ done _ _ _ _ k false unfinished
            (flag.symm ▸ hr) hc) (plain_interleave _ _))
        | update hr =>
          exact .head (.choose (requestAux_drive_update file labels hp _ _ done _ _ _ _ k false unfinished
            (flag.symm ▸ hr)) (plain_commitUpdate _ _)) (.single (.update (requestAux_commitUpdate file labels _ _ _ k false)))
        | memory => simp at silent
      exact go.trans (ih (List.append_eq_nil_iff.mp silent).2 notFinished)
  exact loop run rfl notFinished

theorem driveLinkedProof {ts : List (Nat × (Control × List Frame))} {i : Nat} (hp : Pending ts i)
    {done : List (Nat × (Val × List Access))} {k : List Frame} (flag : taskFlag false k ts = false)
    {v : Val} {ks : List Frame} {m : Mem.Concrete.State} {xs : List Access}
    (h : LinkedStep file labels id addr op old s ⟨.value v,ks,m⟩) (finished : annotationsOnly ks = some xs) :
    LinkedStep file labels id addr op old
      ⟨.interleave done (ts ++ [(i,s.control,s.stack)]),k,s.memory⟩ ⟨.interleave ((i,v,xs) :: done) ts,k,m⟩ := by
  obtain ⟨before,after,front,atom,back⟩ := h.split
  have unfinished := incomplete atom
  have commit : Step file labels false
      ⟨.interleave done (ts ++ [(i,before.control,before.stack)]),k,before.memory⟩ none
      ⟨.commitMemory op.label after.memory (.interleave done (ts ++ [(i,after.control,after.stack)])),k,before.memory⟩ := by
    obtain ⟨cb,kb,mb⟩ := before
    obtain ⟨ca,ka,ma⟩ := after
    have step := routedStepProof atom
    cases step with
    | memory req =>
      exact .choose (requestAux_drive_memory file labels hp _ _ done _ _ _ _ _ k false unfinished
        (flag.symm ▸ req)) (plain_commitMemory _ _ _)
  let task : Task file labels (taskFlag false k ts) after [] v xs m := ⟨ks,flag.symm ▸ back,finished⟩
  exact ⟨_,_,(driveSilent hp flag front unfinished).silentTail commit,.commit atom commit, driveLast file labels hp task⟩

private theorem silentOnly {ops : List Op} (h : RoutedPlan file labels id addr s old ops t)
    (eq : ops = []) : Local file labels false s [] t := by
  induction h with
  | nil _ => exact .refl
  | silent _ front _ ih => exact front.trans (ih eq)
  | cons _ _ _ _ => cases eq

theorem singletonLinkProof {ops : List Op} (h : RoutedPlan file labels id addr s old ops t)
    (eq : ops = [op]) : LinkedStep file labels id addr op old s t := by
  induction h with
  | nil _ => cases eq
  | silent _ front _ ih =>
    obtain ⟨_,_,pre,mem,post⟩ := (ih eq).split
    exact ⟨_,_,front.trans pre,mem,post⟩
  | cons _ link rest _ =>
    obtain ⟨rfl,empty⟩ := List.cons.inj eq
    obtain ⟨_,_,pre,mem,post⟩ := link.split
    exact ⟨_,_,pre,mem,post.trans (silentOnly rest empty)⟩

theorem appendRoutedProof {left right : List Op} (a : RoutedPlan file labels id addr s old left t)
    (b : RoutedPlan file labels id addr t (finalValue old left) right u) :
    RoutedPlan file labels id addr s old (left ++ right) u := by
  induction a with
  | nil _ => exact b
  | silent held step _ ih => exact .silent held step (ih b)
  | cons held node _ ih => exact .cons held node (ih b)

theorem firstFootprintProof {ops : List Op} (h : RoutedPlan file labels id addr s old ops t) :
    InitializedInt.Holds s.memory id addr old := by
  cases h with
  | nil held | silent held _ _ | cons held _ _ => exact held

theorem endFootprintProof {ops : List Op} (h : RoutedPlan file labels id addr s old ops t) :
    InitializedInt.Holds t.memory id addr (finalValue old ops) := by
  induction h with
  | nil held => exact held
  | silent _ _ _ ih | cons _ _ _ ih => exact ih

theorem replayRoutedProof {ops : List Op} (h : RoutedPlan file labels id addr s old ops t) :
    RoutedReplay file labels id addr s old ops (readValues old ops) t (finalValue old ops) ∧
    Run file labels s (ops.map Op.label) t ∧ InitializedInt.Holds t.memory id addr (finalValue old ops) := by
  have go : RoutedReplay file labels id addr s old ops (readValues old ops) t (finalValue old ops) ∧
      Local file labels false s (ops.map Op.label) t ∧ InitializedInt.Holds t.memory id addr (finalValue old ops) := by
    induction h with
    | nil held => exact ⟨.nil held,.refl,held⟩
    | silent held step _ ih => exact ⟨.silent held step ih.1,step.trans ih.2.1,ih.2.2⟩
    | cons held node _ ih => exact ⟨.cons held node ih.1, (linkedLocalProof node).trans ih.2.1, ih.2.2⟩
  exact ⟨go.1,go.2.1.sound,go.2.2⟩

end Silmaril.Cerberus.Core.MemoryTrace.IntSlot
