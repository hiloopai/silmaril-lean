module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Defs
public import Silmaril.Logic.Institution.Room

/-! # Finite trace inclusion over typed resource operations -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution

open CategoryTheory Silmaril.Logic.Institution
open Extension (sum)

variable {I A B : Interface.{0, 0}} {T E F G : Type}

/-- Record the actual reply and observation, or one independent environment transition. -/
inductive Letter (I : Interface.{0, 0}) (T E : Type) where
  | call (t : T) (c : I.Cmd) (r : I.Reply c) (e : E)
  | env

def Letter.step (M : Extension.Model I T E) :
    Letter I T E → M.State → M.State → Prop
  | .call t c r e => M.handle t c r e
  | .env => M.env

def path (M : Extension.Model I T E) : List (Letter I T E) → M.State → M.State → Prop
  | [], s, u => s = u
  | a :: w, s, u => ∃ v, a.step M s v ∧ path M w v u

/-- Relational inclusion with fixed endpoints. An absent consequent forbids the prefix. -/
structure Sentence (I : Interface.{0, 0}) (T E : Type) where
  premise : List (Letter I T E)
  conclusions : List (List (Letter I T E))

def Sentence.map (f : Letter I T E → Letter A T F) (p : Sentence I T E) : Sentence A T F :=
  ⟨p.premise.map f, p.conclusions.map (List.map f)⟩

def holds (M : Extension.Model I T E) (p : Sentence I T E) : Prop :=
  ∀ s u, path M p.premise s u → ∃ w ∈ p.conclusions, path M w s u

def room {C : Type 1} [Category.{0} C] (present : C ⥤ Extension.Model I T E) : Room :=
  ⟨Sentence I T E, Cat.of C, fun M => holds (present.obj M)⟩

def add : Letter I T E → Letter (sum I A) T (E ⊕ F)
  | .env => .env
  | .call t c r e => .call t (.inl c) r (.inl e)

def insert : Letter (sum I B) T (E ⊕ G) → Letter (sum (sum I A) B) T ((E ⊕ F) ⊕ G)
  | .env => .env
  | .call t (.inl c) r e => .call t (.inl (.inl c)) r (Sum.map Sum.inl id e)
  | .call t (.inr c) r e => .call t (.inr c) r (Sum.map Sum.inl id e)

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Institution
