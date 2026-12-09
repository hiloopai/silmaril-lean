module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Fifo.Defs
public import Silmaril.X86.MemoryModel.SparcTsoFifo.Thms

/-!
# SC as immediate flushing on the FIFO TSO machine: proofs
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC.Proofs

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoSC
open Silmaril.X86.MemoryModel.SparcTsoFifo
open Silmaril.Memory (Execution)

universe u

variable {Tid Addr Val : Type u}

/-- Split a run at an append. -/
theorem execution_append_iff {S L : Type u} {step : S → L → S → Prop} {s u : S}
    {xs ys : List L} :
    Execution step s (xs ++ ys) u ↔ ∃ m, Execution step s xs m ∧ Execution step m ys u := by
  induction xs generalizing s with
  | nil => exact ⟨fun h => ⟨s, .nil s, h⟩, fun ⟨m, hm, h⟩ => by cases hm; exact h⟩
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | cons hs h =>
        obtain ⟨m, hm, h'⟩ := ih.mp h
        exact ⟨m, .cons hs hm, h'⟩
    · rintro ⟨m, hm, h⟩
      cases hm with
      | cons hs hm => exact .cons hs (ih.mpr ⟨m, hm, h⟩)

theorem execution_singleton_iff {S L : Type u} {step : S → L → S → Prop} {s u : S} {x : L} :
    Execution step s [x] u ↔ step s x u :=
  ⟨fun h => by cases h with | cons hs h => cases h; exact hs, fun h => .cons h (.nil _)⟩

variable [DecidableEq Tid] [DecidableEq Addr]

local notation "embed" => Silmaril.Memory.TSO.embed (Tid := Tid)

/-- One SC event is exactly its immediately flushed actions from an empty-buffer state. -/
theorem exec_flushImm_iff {h : Addr → Val} {e : Silmaril.Memory.Event Tid Addr Val}
    {s' : Silmaril.X86.MemoryModel.Tso.State Tid Addr Val} :
    Execution TStep (embed h) (flushImm e) s' ↔
      ∃ h', Silmaril.Memory.SC.Step h e h' ∧ s' = embed h' := by
  cases e with
  | load t x v =>
    rw [flushImm, execution_singleton_iff, tstep_read_iff]
    constructor
    · intro hs
      cases hs
      exact ⟨h, by simpa [Silmaril.Memory.TSO.readValue, Silmaril.Memory.TSO.embed,
        Silmaril.Memory.TSO.readBuffer] using Silmaril.Memory.SC.Step.load h t x, rfl⟩
    · rintro ⟨h', hs, rfl⟩
      cases hs
      have := Silmaril.Memory.TSO.Step.load (embed h) t x
      simpa [Silmaril.Memory.TSO.readValue, Silmaril.Memory.TSO.embed,
        Silmaril.Memory.TSO.readBuffer] using this
  | store t x v =>
    have hmid : ∀ s₁, TStep (embed h) (t, .bufWrite x v) s₁ ↔
        s₁ = Silmaril.Memory.TSO.enqueue (embed h) t x v := by
      intro s₁; rw [tstep_bufWrite_iff]
      exact ⟨fun hs => by cases hs; rfl, fun hs => hs ▸ .store _ t x v⟩
    have hfin : ∀ s₂, TStep (Silmaril.Memory.TSO.enqueue (embed h) t x v) (t, .write x v) s₂ ↔
        s₂ = embed (Function.update h x v) := by
      intro s₂; rw [tstep_write_iff]
      constructor
      · rintro ⟨rest, hb, rfl⟩
        simp [Silmaril.Memory.TSO.enqueue, Silmaril.Memory.TSO.embed] at hb
        subst hb
        simp [Silmaril.Memory.TSO.enqueue, Silmaril.Memory.TSO.embed]
      · rintro rfl
        refine ⟨[], by simp [Silmaril.Memory.TSO.enqueue, Silmaril.Memory.TSO.embed], ?_⟩
        simp [Silmaril.Memory.TSO.enqueue, Silmaril.Memory.TSO.embed]
    rw [flushImm, show [(t, Act.bufWrite x v), (t, Act.write x v)] =
      [(t, Act.bufWrite x v)] ++ [(t, Act.write x v)] from rfl, execution_append_iff]
    simp only [execution_singleton_iff, hmid, exists_eq_left, hfin]
    constructor
    · rintro rfl; exact ⟨_, .store h t x v, rfl⟩
    · rintro ⟨h', hs, rfl⟩; cases hs; rfl
  | fence t =>
    rw [flushImm, execution_singleton_iff, tstep_skip_iff]
    constructor
    · rintro rfl; exact ⟨h, .fence h t, rfl⟩
    · rintro ⟨h', hs, rfl⟩; cases hs; rfl

/-- SC runs are exactly the immediately flushed machine runs from empty buffers. -/
theorem exec_flatMap_flushImm_iff {h : Addr → Val}
    {es : List (Silmaril.Memory.Event Tid Addr Val)}
    {s' : Silmaril.X86.MemoryModel.Tso.State Tid Addr Val} :
    Execution TStep (embed h) (es.flatMap flushImm) s' ↔
      ∃ h', Execution Silmaril.Memory.SC.Step h es h' ∧ s' = embed h' := by
  induction es generalizing h with
  | nil =>
    simp only [List.flatMap_nil]
    constructor
    · intro hx; cases hx; exact ⟨h, .nil h, rfl⟩
    · rintro ⟨h', hx, rfl⟩; cases hx; exact .nil _
  | cons e es ih =>
    rw [List.flatMap_cons, execution_append_iff]
    constructor
    · rintro ⟨m, hm, hr⟩
      obtain ⟨h₁, hs, rfl⟩ := exec_flushImm_iff.mp hm
      obtain ⟨h', hx, rfl⟩ := ih.mp hr
      exact ⟨h', .cons hs hx, rfl⟩
    · rintro ⟨h', hx, rfl⟩
      cases hx with
      | @cons _ h₁ _ _ _ hs hx =>
        exact ⟨embed h₁, exec_flushImm_iff.mpr ⟨h₁, hs, rfl⟩, ih.mpr ⟨h', hx, rfl⟩⟩

omit [DecidableEq Tid] [DecidableEq Addr] in
/-- Deleting buffer writes from the flushed actions leaves the paper action. -/
theorem eraseBuf_flushImm (e : Silmaril.Memory.Event Tid Addr Val) :
    eraseBuf ((flushImm e).map Prod.snd) = [eventAct e] := by
  cases e <;> rfl

omit [DecidableEq Tid] [DecidableEq Addr] in
theorem eraseBuf_flatMap_flushImm (es : List (Silmaril.Memory.Event Tid Addr Val)) :
    eraseBuf ((es.flatMap flushImm).map Prod.snd) = es.map eventAct := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.map_append, eraseBuf, List.filter_append, ← eraseBuf, ← eraseBuf,
      eraseBuf_flushImm, ih]
    rfl

omit [DecidableEq Tid] [DecidableEq Addr] in
/-- The observable machine events: loads and stores, with fences silent. -/
theorem observe_flushImm (e : Silmaril.Memory.Event Tid Addr Val) :
    observe (flushImm e) =
      match e with
      | .fence _ => []
      | e => [e] := by
  cases e <;> rfl

end Silmaril.X86.MemoryModel.SparcTsoSC.Proofs
