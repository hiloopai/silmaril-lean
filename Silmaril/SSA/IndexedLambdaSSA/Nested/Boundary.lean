module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Linked
public import Silmaril.SSA.IndexedLambdaSSA.Nested.Projection
public import Silmaril.SSA.IndexedLambdaSSA.Nested.Interaction

/-! # Small programs separating three notions of observation -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested.Boundary

open CategoryTheory Silmaril.Isotope
open Isotope.Institution (InstrSig)
open Isotope.Institution.Acyclic

def sig : InstrSig (Ty Unit) Bool :=
  @InstrSig.mk _ _ Bool ⟨fun _ => .unit, fun _ => .unit⟩ ⟨fun _ => true⟩

def collapse : sig ⟶ sig :=
  ⟨fun _ => false, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

def idx : Native.NativeIndex (Ty Unit) := ⟨0, .nil, 1, fun _ => .unit⟩

def call (f : Bool) : Institution.RegionSide .mixed sig idx :=
  ⟨.br 0 (.op f (.tuple (.indexed (.inr rfl)) Fin.elim0)), .br rfl (.op (.tuple Fin.elim0 (fun i => i.elim0)))⟩

def off : Typed.Model Unit Unit sig := ⟨fun _ _ => Outcomes.stuck⟩

/-- Malformed as a typed program. Eliminating unit as an empty sum
gets stuck, even though the expansion contains a private backedge. -/
def bad : Region .indexed Bool :=
  .matchSum (.indexed (.inl rfl)) (.tuple (.indexed (.inl rfl)) Fin.elim0) Fin.elim0

/-- In contrast every step of this backedge is enabled. -/
def spin : Region .indexed Bool :=
  .cfg (.br 0 (.tuple (.indexed (.inl rfl)) Fin.elim0)) 1 (fun _ => .br 0 (.tuple (.indexed (.inl rfl)) Fin.elim0))

end Silmaril.SSA.IndexedLambdaSSA.Nested.Boundary
