module

public import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Defs
import Silmaril.Cerberus.Core.MemoryTrace.Thms
import Silmaril.Cerberus.Mem.InitializedInt.Thms

public section

namespace Silmaril.Cerberus.Core.MemoryTrace.IntSlot

open Dynamics Mem.Concrete

variable {file : Program} {labels : Labels} {id addr old : Int}

/-- Work at the actual ready primitive, with its complete caller stack. The
access annotation keeps any exclusion token already in that stack. -/
theorem primitive (op : Op) (ann : List Annot) (k : List Frame) {m : Mem.Concrete.State}
    (h : InitializedInt.Holds m id addr old) :
    ∃ m', Step file labels false ((op.ready id addr ann k).at m) (some op.label)
      ((op.returned old addr k).at m') ∧ InitializedInt.Holds m' id addr (op.next old) := by
  let tags : Mem.Concrete.Tags := ⟨file.tagDefs,m.enumTypes⟩
  have access := h.access tags ann
  cases op with
  | read =>
    have hr := h.load tags ann
    refine ⟨{m with lastUsed := some id}, .memory ?_, ?_⟩
    · simp [Op.ready, Op.returned, Op.label, requestAux, awaitsScheduling, memoryRequest, tags] at hr access ⊢
      rw [hr, access]
      rfl
    · exact ⟨h.aligned, ⟨h.live.alive,h.live.found⟩, h.bounded, h.bytes, h.plain⟩
  | write z fits =>
    obtain ⟨m', hw, held⟩ := InitializedInt.store tags ann m id addr z h.aligned h.live fits
    refine ⟨m', .memory ?_, held⟩
    simp [Op.ready, Op.returned, Op.label, requestAux, awaitsScheduling, memoryRequest,
      toMemory, objectMemory, Mem.Concrete.intType, Dynamics.intType, Mem.Concrete.unatomic, tags] at hw access ⊢
    simp [hw, access]
    rfl

theorem replayLocal {a b : Cursor} {ops : List Op} (p : Plan file labels id addr a ops b)
    {m : Mem.Concrete.State} (h : InitializedInt.Holds m id addr old) :
    ∃ m', Replay file labels id addr (a.at m) old ops (readValues old ops) (b.at m') (finalValue old ops) ∧
      InitializedInt.Holds m' id addr (finalValue old ops) := by
  induction p generalizing m old with
  | nil c => exact ⟨m, .nil h, h⟩
  | @cons a b c op ops segment _ ih =>
    obtain ⟨m₁, before, frame⟩ := segment.enter old m h
    have h₁ := h.preserved frame
    obtain ⟨m₂, step, h₂⟩ := primitive (file := file) (labels := labels) op segment.ann segment.stack h₁
    obtain ⟨m₃, after, frame'⟩ := segment.leave old m₂ h₂
    have h₃ := h₂.preserved frame'
    obtain ⟨last, tail, final⟩ := ih h₃
    exact ⟨last, .cons h h₁ before step h₂ after h₃ tail, final⟩

theorem Replay.toLocal {s t : Dynamics.State} {ops : List Op} {obs : List Int} {final : Int}
    (h : Replay file labels id addr s old ops obs t final) : Local file labels false s (ops.map Op.label) t := by
  induction h with
  | nil => exact .refl
  | cons _ _ enter step _ leave _ _ ih =>
    exact (enter.tail step |>.thenSilent leave).trans ih

theorem latestProof (old : Int) (ops : List Op) : finalValue old ops = (latestWrite ops).getD old := by
  induction ops generalizing old with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | read => exact ih old
    | write z fits =>
      change finalValue z ops = ((latestWrite ops).orElse (fun _ => some z)).getD old
      rw [ih z]
      cases latestWrite ops <;> rfl

theorem observationsAppend (old : Int) (xs ys : List Op) :
    readValues old (xs ++ ys) = readValues old xs ++ readValues (finalValue old xs) ys := by
  induction xs generalizing old with
  | nil => rfl
  | cons op ops ih => simp [readValues, finalValue, ih, List.append_assoc]

theorem replayProof {a b : Cursor} {ops : List Op} (p : Plan file labels id addr a ops b)
    {m : Mem.Concrete.State} (h : InitializedInt.Holds m id addr old) :
    ∃ m', Replay file labels id addr (a.at m) old ops (readValues old ops) (b.at m') (finalValue old ops) ∧
      Run file labels (a.at m) (ops.map Op.label) (b.at m') ∧
      InitializedInt.Holds m' id addr (finalValue old ops) := by
  obtain ⟨m', r, hf⟩ := replayLocal p h
  exact ⟨m',r,r.toLocal.sound,hf⟩

end Silmaril.Cerberus.Core.MemoryTrace.IntSlot
