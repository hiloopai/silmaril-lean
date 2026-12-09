module

public import Silmaril.X86.MemoryModel.BrookesSC.Defs
public import Silmaril.Semantics.Brookes.Thms
public import Silmaril.Logic.BrookesSC.Concrete.Thms

/-! # SC heaps and Brookes SC stores: proofs -/

@[expose] public section

namespace Silmaril.X86.MemoryModel.BrookesSC.Proofs

open Silmaril.Logic.BrookesSC Silmaril.Logic.BrookesSC.Concrete Silmaril.Semantics.Brookes
open Silmaril.X86.MemoryModel.BrookesSC

universe u

variable {Tid Addr Val : Type u}

theorem eq_storeOf (s : Store (world Tid Addr Val)) : s = storeOf s.memory := by
  cases s with
  | mk memory owner =>
    have : owner = fun m => m.elim := funext fun m => m.elim
    subst this; rfl

variable [DecidableEq Tid] [DecidableEq Addr]

theorem eventTrans_iff {h : Addr → Val} {e : Silmaril.Memory.Event Tid Addr Val}
    {s' : Store (world Tid Addr Val)} :
    EventTrans e (storeOf h) s' ↔ ∃ h', Silmaril.Memory.SC.Step h e h' ∧ s' = storeOf h' := by
  cases e with
  | load t x v =>
    simp only [EventTrans, Store.step, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨h, .load h t x, rfl⟩
    · rintro ⟨h', hs, rfl⟩; cases hs; exact ⟨rfl, rfl⟩
  | store t x v =>
    simp only [EventTrans, Store.step, Option.some.injEq, Prod.mk.injEq, true_and]
    constructor
    · rintro rfl; exact ⟨_, .store h t x v, rfl⟩
    · rintro ⟨h', hs, rfl⟩; cases hs; rfl
  | fence t =>
    simp only [EventTrans]
    constructor
    · rintro rfl; exact ⟨h, .fence h t, rfl⟩
    · rintro ⟨h', hs, rfl⟩; cases hs; rfl

omit [DecidableEq Tid] [DecidableEq Addr] in
theorem runs_nil {S : Type u} {s t : S} (h : Runs s [] t) : s = t := by cases h; rfl

omit [DecidableEq Tid] [DecidableEq Addr] in
theorem runs_cons {S : Type u} {s t : S} {p : Transition S} {tr : Trace S} :
    Runs s (p :: tr) t ↔ p.1 = s ∧ Runs p.2 tr t := by
  obtain ⟨a, b⟩ := p
  constructor
  · intro h; cases h with | cons h => exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩; exact .cons h

theorem execution_iff_runs {h h' : Addr → Val} {es : List (Silmaril.Memory.Event Tid Addr Val)} :
    Silmaril.Memory.Execution Silmaril.Memory.SC.Step h es h' ↔
      ∃ tr, Runs (storeOf h) tr (storeOf h') ∧
        List.Forall₂ (fun e (p : Transition (Store (world Tid Addr Val))) => EventTrans e p.1 p.2)
          es tr := by
  induction es generalizing h with
  | nil =>
    constructor
    · intro hx; cases hx; exact ⟨[], .nil _, .nil⟩
    · rintro ⟨tr, hr, hf⟩
      cases hf
      have : h = h' := congrArg Store.memory (runs_nil hr)
      subst this; exact .nil h
  | cons e es ih =>
    constructor
    · intro hx
      cases hx with
      | @cons _ h₁ _ _ _ hs hx =>
        obtain ⟨tr, hr, hf⟩ := ih.mp hx
        exact ⟨(storeOf h, storeOf h₁) :: tr, .cons hr,
          .cons (eventTrans_iff.mpr ⟨h₁, hs, rfl⟩) hf⟩
    · rintro ⟨tr, hr, hf⟩
      cases hf with
      | @cons _ p _ tr hp hf =>
        obtain ⟨hp1, hr⟩ := runs_cons.mp hr
        rw [hp1] at hp
        obtain ⟨h₁, hs, hp2⟩ := eventTrans_iff.mp hp
        rw [hp2] at hr
        exact .cons hs (ih.mpr ⟨tr, hr, hf⟩)

/-- A primitive's Brookes behaviour completes on SC heaps exactly as the SC step. -/
theorem load_completes_iff {h h' : Addr → Val} {t : Tid} {m : AccessMode} {x : Addr} {v : Val} :
    (primitive (W := world Tid Addr Val) (.load t m x)).completes (storeOf h) (storeOf h') v ↔
      Silmaril.Memory.SC.Step h (.load t x v) h' := by
  rw [primitive_completes_iff]
  cases m <;>
  · simp only [Store.step, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, he⟩
      have : h = h' := congrArg Store.memory he
      subst this; exact .load h t x
    · intro hs; cases hs; exact ⟨rfl, rfl⟩

theorem store_completes_iff {h h' : Addr → Val} {t : Tid} {m : AccessMode} {x : Addr} {v : Val} :
    (primitive (W := world Tid Addr Val) (.store t m x v)).completes (storeOf h) (storeOf h') ⟨⟩ ↔
      Silmaril.Memory.SC.Step h (.store t x v) h' := by
  rw [primitive_completes_iff]
  cases m <;>
  · simp only [Store.step, Option.some.injEq, Prod.mk.injEq, true_and]
    constructor
    · intro he
      have : Function.update h x v = h' := congrArg Store.memory he
      subst this; exact .store h t x v
    · intro hs; cases hs; rfl

end Silmaril.X86.MemoryModel.BrookesSC.Proofs
