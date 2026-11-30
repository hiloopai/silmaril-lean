module

public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Thms
public import Silmaril.SSA.Isotope.LetParIter.Equations.Defs

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Regression

open LetIter.ProofRelevant.LocallyNameless
open Silmaril.Semantics.Brookes.Divergence

abbrev Γ : Ctx Unit SCType := .nil
abbrev β : BoundCtx SCType 0 := .nil
abbrev load : LetIter.LocallyNameless.Tm Unit Instr 0 := .op (.load true) .unit

def exactLoad : LetIter.LocallyNameless.Derivation Instr Γ β load word :=
  .op .unit

def exactLet : LetIter.LocallyNameless.Derivation Instr Γ β (.let₁ load (.bv 0)) word :=
  .let₁ exactLoad .bv

/-- Build the actual native equation witness at the exact imported endpoints. -/
theorem imported_eta :
    LetParIter.Equiv (⊥ : Bool) Γ (LetParIter.derivation exactLet)
      (LetParIter.derivation exactLoad) := by
  apply LetParIter.Equiv.native exactLet exactLoad
  exact ⟨.letEta (LetParIter.nativeTyping exactLoad)⟩

/-- The endpoint bridge retains the entire machine for the effectful let. -/
theorem exact_endpoint :
    lowerNative (LetParIter.nativeTyping exactLet) PUnit.unit PUnit.unit =
      lower (LetParIter.derivation exactLet) PUnit.unit PUnit.unit :=
  lowerNative_nativeTyping exactLet _ _

def castLoad : HasType Instr Γ β load Silmaril.unit :=
  .sub (.sub (.op .unit) (.unit word)) (.refl Silmaril.unit)

def castMachine := lowerNative castLoad PUnit.unit PUnit.unit

/-- The load is visible in the nested cast machine even when it leaves the
store unchanged. -/
theorem cast_load_visible (x : Nat) :
    castMachine.machine.Steps (.inl (.inl (.inr ⟨(), none⟩)))
      (.visible (state x none, state x none)) (.inl (.inl (.inr ⟨(), some x⟩))) :=
  ⟨.inl (.inr ⟨(), some x⟩), ⟨.inr ⟨(), some x⟩,
    ⟨⟨(), some x⟩, ⟨some x, ⟨x, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- The nested cast machine returns unit after the load and the silent
coercion dispatches. -/
theorem nested_coercions (x : Nat) :
    castMachine.machine.Finishes castMachine.entry
      [(state x none, state x none), (state x none, state x none),
       (state x none, state x none), (state x none, state x none),
       (state x none, state x none)] () := by
  let s := state x none
  have first := Machine.Finishes.done (machine := castMachine.machine)
    (x := .inr ⟨(), ()⟩) (a := ()) rfl s
  have castOuter := Machine.Finishes.step (machine := castMachine.machine)
    (x := .inl (.inr ⟨x, ()⟩)) (label := .silent) (s := s) (t := s) ⟨rfl, rfl⟩ rfl first
  have castInner := Machine.Finishes.step (machine := castMachine.machine)
    (x := .inl (.inl (.inr ⟨(), some x⟩))) (label := .silent) (s := s) (t := s)
    ⟨.inr ⟨x, ()⟩, ⟨rfl, rfl⟩, rfl⟩ rfl castOuter
  have loaded := Machine.Finishes.step (machine := castMachine.machine)
    (x := .inl (.inl (.inr ⟨(), none⟩))) (label := .visible (s, s)) (s := s) (t := s)
    (cast_load_visible x) rfl castInner
  exact .step (label := .silent) (s := s) (t := s)
    ⟨.inl (.inr ⟨(), none⟩), ⟨.inr ⟨(), none⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩ rfl loaded

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native.Regression
