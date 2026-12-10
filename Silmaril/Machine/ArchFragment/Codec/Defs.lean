module

public import Mathlib.Logic.Equiv.Prod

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

/-- Install with a local instance when a carrier implements a larger set.
The explicit inclusion avoids guessing a superset in instance search. -/
abbrev Implements.restrict {F : Type u} {Reg : Type v} {V : Reg → Type w}
    {S T : Reg → Bool} [Implements F Reg V T] (h : RegisterSubset S T) : Implements F Reg V S :=
  ⟨fun f => Registers.restrict h (Implements.read f)⟩

/-- Lift a view to a carrier with additional state. -/
abbrev Implements.via {F G : Type u} {Reg : Type v} {V : Reg → Type w}
    {S : Reg → Bool} [Implements F Reg V S] (project : G → F) : Implements G Reg V S :=
  ⟨fun g => Implements.read (project g)⟩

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

/-- A common source of both total capabilities. A codec may instead
supply just a relation or any of the four independent capabilities. -/
class Bijection (Ty : Type u) (Regs : Type v) where
  equiv : Ty ≃ Regs

namespace Bijection

variable {Ty : Type u} {Regs : Type v} [Bijection Ty Regs]

/-- Inherit a lower-level value's codec through a lossless conversion. -/
abbrev via {High : Type w} (e : High ≃ Ty) : Bijection High Regs :=
  ⟨e.trans equiv⟩

/-- Use an exact register selection in place of a convenient tuple. -/
abbrev on {Obs : Type w} (e : Regs ≃ Obs) : Bijection Ty Obs :=
  ⟨equiv.trans e⟩

instance : SimplyRepresented Ty Regs := ⟨fun x r => equiv x = r⟩

instance : TotalRepr Ty Regs := ⟨equiv, fun _ _ h => h, fun _ _ h => h⟩

instance : TotalParse Ty Regs where
  parse := equiv.symm
  sound r _ h := h ▸ equiv.apply_symm_apply r
  complete _ x h := h ▸ equiv.symm_apply_apply x

end Bijection

variable {Ty : Type u} {Regs : Type v} [SimplyRepresented Ty Regs]

instance (priority := low) PartialRepr.ofTotal [TotalRepr Ty Regs] : PartialRepr Ty Regs where
  repr? x := some (TotalRepr.repr x)
  sound x r h := TotalRepr.sound x r (Option.some.inj h)
  complete x r h := congrArg some (TotalRepr.complete x r h)

instance (priority := low) PartialParse.ofTotal [TotalParse Ty Regs] : PartialParse Ty Regs where
  parse? r := some (TotalParse.parse r)
  sound r x h := TotalParse.sound r x (Option.some.inj h)
  complete r x h := congrArg some (TotalParse.complete r x h)

/-- Refining the value domain retains the encoder and filters parser successes. -/
instance (P : Ty → Prop) : SimplyRepresented (Subtype P) Regs :=
  ⟨fun x r => SimplyRepresented.related x.val r⟩

instance (P : Ty → Prop) [TotalRepr Ty Regs] : TotalRepr (Subtype P) Regs :=
  ⟨fun x => TotalRepr.repr x.val, fun x => TotalRepr.sound x.val, fun x => TotalRepr.complete x.val⟩

instance (P : Ty → Prop) [PartialRepr Ty Regs] : PartialRepr (Subtype P) Regs :=
  ⟨fun x => PartialRepr.repr? x.val, fun x => PartialRepr.sound x.val, fun x => PartialRepr.complete x.val⟩

def checkedParse [PartialParse Ty Regs] (P : Ty → Prop) [DecidablePred P] (r : Regs) :
    Option (Subtype P) := do
  let x ← PartialParse.parse? r
  if h : P x then some ⟨x, h⟩ else none

namespace Registers

variable {R : Type} [DecidableEq R] {V : R → Type}

def names (ks : List R) : R → Bool := fun k => decide (k ∈ ks)

/-- A heterogeneously typed product in list order. -/
def Tuple (V : R → Type) : List R → Type
  | [] => Unit
  | k :: ks => V k × Tuple V ks

def cons (k : R) (ks : List R) (x : V k × Registers R V (names ks)) :
    Registers R V (names (k :: ks)) := fun ⟨r, h⟩ =>
  if e : k = r then e ▸ x.1
  else x.2 ⟨r, by simpa [names, Ne.symm e] using h⟩

def uncons (k : R) (ks : List R) (x : Registers R V (names (k :: ks))) :
    V k × Registers R V (names ks) :=
  (x ⟨k, by simp [names]⟩,
    fun r => x ⟨r.val, by simp [names, of_decide_eq_true r.property]⟩)

end Registers
end Silmaril.Machine.ArchFragment
