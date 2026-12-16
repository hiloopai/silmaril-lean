module

public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Models.Defs
public import Silmaril.Logic.Institution.Room
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! # An institution for finite schedules over nested request families -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Alloc.Institution

open CategoryTheory Silmaril.Logic.Institution Extension

variable {I A : Interface.{0, 0}} {T E F : Type}

/-- A timed word records environment steps and fixes the *actual* replies. -/
abbrev Letter (I : Interface.{0, 0}) (T E : Type) := Option (Record I T × E)

def move (M : Extension.Model I T E) : Letter I T E → M.State → M.State → Prop
  | none => M.env
  | some ((t, ⟨c, r⟩), e) => M.handle t c r e

def path (M : Extension.Model I T E) : List (Letter I T E) → M.State → M.State → Prop
  | [], s, u => s = u
  | l :: w, s, u => ∃ v, move M l s v ∧ path M w v u

/-- Satisfaction means feasibility somewhere. Initial and final conditions
are deliberately absent. The corridor proof also works at fixed endpoints. -/
abbrev room (I : Interface.{0, 0}) (T E : Type) : Room where
  Sen := List (Letter I T E)
  Mod := Cat.of (Extension.Model I T E)
  Sat M w := ∃ s u, path M w s u

/-- Keep only matching left command and event tags. -/
def reduct (I A : Interface.{0, 0}) (T E F : Type) :
    Extension.Model (sum I A) T (E ⊕ F) ⥤ Extension.Model I T E where
  obj M := ⟨M.State, fun t c r e => M.handle t (.inl c) r (.inl e), M.env⟩
  map f := ⟨f.fn, fun h => f.handles h, fun h => f.steps h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem reduct_combined (M : Extended I A T E F) :
    (reduct I A T E F).obj (combined M) = (Extension.forget I A T E F).obj M := rfl

def embed : Letter I T E → Letter (sum I A) T (E ⊕ F)
  | none => none
  | some ((t, ⟨c, r⟩), e) => some ((t, ⟨.inl c, r⟩), .inl e)

theorem move_embed (M : Extension.Model (sum I A) T (E ⊕ F)) (l : Letter I T E) :
    move M (embed l) = move ((reduct I A T E F).obj M) l := by
  rcases l with _ | ⟨⟨t, c, r⟩, e⟩ <;> rfl

theorem path_embed (M : Extension.Model (sum I A) T (E ⊕ F)) (w : List (Letter I T E)) :
    path M (w.map embed) = path ((reduct I A T E F).obj M) w := by
  induction w with
  | nil => rfl
  | cons l w ih => funext s u; simp only [List.map_cons, path, move_embed, ih]; rfl

def corridor (I A : Interface.{0, 0}) (T E F : Type) :
    room I T E ⟶ room (sum I A) T (E ⊕ F) where
  sen := List.map embed
  mod := reduct I A T E F
  sat M w := by
    change (∃ s u, path M (w.map embed) s u) ↔ _
    rw [path_embed]
    rfl

/-- Signatures ordered by inclusion: base, allocation, then array allocation. -/
def institution (I : Interface.{0, 0}) (T E : Type) : ComposableArrows Room 2 :=
  ComposableArrows.mk₂ (corridor I api T E (Event T))
    (corridor (sum I api) callocAPI T (E ⊕ Event T) (Record callocAPI T))

end Silmaril.Machine.MemInterface.V2.Sail.Alloc.Institution
