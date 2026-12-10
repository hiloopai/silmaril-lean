module

public import Mathlib.Data.Bool.Basic

set_option warn.classDefReducibility false

/-!
# Generic architecture-fragment observations and codecs

A register observation is indexed by a Boolean register predicate.  The predicate is a
first-class value, so named register sets, unions and arbitrary subsets all use the same API.
A carrier may expose a set directly or expose a complete file from which every subset view is
obtained.  The latter is intentionally a separate class: implementations may carry extra state.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment

universe u v w

/-- A typed observation of exactly the registers selected by `S`. -/
def Registers (Reg : Type u) (Value : Reg → Type v) (S : Reg → Bool) : Type (max u v) :=
  ∀ r : {r // S r = true}, Value r.1

/-- A register-set inclusion, extensional over the selected names. -/
def RegisterSubset {Reg : Type u} (S T : Reg → Bool) : Prop :=
  ∀ r, S r = true → T r = true

namespace Registers

variable {Reg : Type u} {Value : Reg → Type v} {S T : Reg → Bool}

/-- Restrict a larger observation to a subset. -/
def restrict (h : RegisterSubset S T) (x : Registers Reg Value T) :
    Registers Reg Value S :=
  fun r => x ⟨r.1, h r.1 r.2⟩

@[simp] theorem restrict_apply (h : RegisterSubset S T) (x : Registers Reg Value T)
    (r : {r // S r = true}) : restrict h x r = x ⟨r.1, h r.1 r.2⟩ := rfl

end Registers

/-- A carrier which exposes a particular register set. -/
class Implements (F : Type u) (Reg : Type v) (Value : Reg → Type w) (S : Reg → Bool) where
  read : F → Registers Reg Value S

/-- A complete typed register file.  Its carrier may contain arbitrary additional state. -/
class CompleteFile (F : Type u) (Reg : Type v) (Value : Reg → Type w) where
  read : F → ∀ r, Value r

/-- Every complete file implements every register subset by restriction. -/
instance (F : Type u) (Reg : Type v) (Value : Reg → Type w) (S : Reg → Bool)
    [CompleteFile F Reg Value] : Implements F Reg Value S where
  read f := fun r => CompleteFile.read f r.1

/-- The selected view of an implementation. -/
def View (Reg : Type v) (Value : Reg → Type w) (S : Reg → Bool) (F : Type u)
    [Implements F Reg Value S] (f : F) : Registers Reg Value S :=
  Implements.read f

/-- A semantic relation between an abstract value and an exact register observation. -/
class SimplyRepresented (Ty : Type u) (Regs : Type v) where
  related : Ty → Regs → Prop

infix:50 " -|> " => SimplyRepresented

namespace SimplyRepresented

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

/-- The relation supplied by the `-|>` instance. -/
def Rel (x : Ty) (r : Regs) : Prop := SimplyRepresented.related x r

/-- Restrict a representation relation to values satisfying `P`. -/
def refine (P : Ty → Prop) : Ty → Regs → Prop :=
  fun x r => P x ∧ SimplyRepresented.related x r

end SimplyRepresented

/-- A partial representation with exact soundness and completeness laws. -/
class PartialRepr (Ty : Type u) (Regs : Type v) [SimplyRepresented Ty Regs] where
  repr? : Ty → Option Regs
  sound : ∀ x r, repr? x = some r → SimplyRepresented.related x r
  complete : ∀ x r, SimplyRepresented.related x r → repr? x = some r

/-- A total representation with exact soundness and completeness laws. -/
class TotalRepr (Ty : Type u) (Regs : Type v) [SimplyRepresented Ty Regs] where
  repr : Ty → Regs
  sound : ∀ x r, repr x = r → SimplyRepresented.related x r
  complete : ∀ x r, SimplyRepresented.related x r → repr x = r

/-- A partial parser with exact soundness and completeness laws. -/
class PartialParse (Ty : Type u) (Regs : Type v) [SimplyRepresented Ty Regs] where
  parse? : Regs → Option Ty
  sound : ∀ r x, parse? r = some x → SimplyRepresented.related x r
  complete : ∀ r x, SimplyRepresented.related x r → parse? r = some x

/-- A total parser with exact soundness and completeness laws. -/
class TotalParse (Ty : Type u) (Regs : Type v) [SimplyRepresented Ty Regs] where
  parse : Regs → Ty
  sound : ∀ r x, parse r = x → SimplyRepresented.related x r
  complete : ∀ r x, SimplyRepresented.related x r → parse r = x

/-- A lossless conversion between two carriers. -/
structure Lossless (A : Type u) (B : Type v) where
  to : A → B
  of : B → A
  left_inv : ∀ a, of (to a) = a
  right_inv : ∀ b, to (of b) = b

namespace Lossless

variable {Ty : Type w} {A : Type u} {B : Type v}

/-- Transport an observation relation through a lossless carrier conversion. -/
def transport (e : Lossless A B) (R : Ty → A → Prop) : Ty → B → Prop :=
  fun x b => R x (e.of b)

theorem transport_iff (e : Lossless A B) (R : Ty → A → Prop) (x : Ty) (b : B) :
    transport e R x b ↔ R x (e.of b) := Iff.rfl

end Lossless

namespace PartialRepr

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

/-- Convert a total representation into a partial one. -/
def ofTotal [TotalRepr Ty Regs] : PartialRepr Ty Regs where
  repr? x := some (TotalRepr.repr x)
  sound x r h := by
    cases h
    exact TotalRepr.sound x _ rfl
  complete x r h := by
    simpa using TotalRepr.complete x r h

end PartialRepr

namespace TotalRepr

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

/-- Convert a partial representation into a total one when it is everywhere defined. -/
noncomputable def ofPartial [PartialRepr Ty Regs]
    (hdef : ∀ x, ∃ r, PartialRepr.repr? (Ty := Ty) (Regs := Regs) x = some r) : TotalRepr Ty Regs where
  repr x := (hdef x).choose
  sound x r hr := by
    apply PartialRepr.sound x r
    exact (hdef x).choose_spec.trans (congrArg some hr)
  complete x r hr := by
    have hc := PartialRepr.complete x r hr
    exact Option.some.inj ((hdef x).choose_spec.symm.trans hc)

end TotalRepr

namespace PartialParse

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

/-- Convert a total parser into a partial one. -/
def ofTotal [TotalParse Ty Regs] : PartialParse Ty Regs where
  parse? r := some (TotalParse.parse r)
  sound r x h := by
    cases h
    exact TotalParse.sound r _ rfl
  complete r x h := by
    simpa using TotalParse.complete r x h

end PartialParse

namespace TotalParse

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

/-- Convert a partial parser into a total one when it is everywhere defined. -/
noncomputable def ofPartial [PartialParse Ty Regs]
    (hdef : ∀ r, ∃ x, PartialParse.parse? (Ty := Ty) (Regs := Regs) r = some x) : TotalParse Ty Regs where
  parse r := (hdef r).choose
  sound r x hx := by
    apply PartialParse.sound r x
    exact (hdef r).choose_spec.trans (congrArg some hx)
  complete r x hx := by
    have hc := PartialParse.complete r x hx
    exact Option.some.inj ((hdef r).choose_spec.symm.trans hc)

end TotalParse

end Silmaril.Machine.ArchFragment
