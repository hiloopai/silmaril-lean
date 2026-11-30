module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Transport.Substitution.Thms

open Silmaril Isotope
open BrookesLetParIter BrookesLetParIter.Divergence
open LetIter.ProofRelevant.Semantics
open LetParIter
open Semantics.Brookes.Divergence

private abbrev Γ : Ctx Unit SCType := .nil
private abbrev β : BoundCtx SCType 1 := .snoc .nil word
private abbrev γ : CtxDen Γ := PUnit.unit

private def identity : Parallel.Derivation Instr Γ β
    (.op .identity (.bv 0) : LetParIter.Tm Unit Instr 1) word :=
  .op .bv

private theorem identity_pure : Parallel.Pure (⊥ : Bool)
    (.op .identity (.bv 0) : LetParIter.Tm Unit Instr 1) :=
  .op rfl .bv

example (x : Nat) (s : Store) :
    let p := lower (.par identity identity) γ (PUnit.unit, x)
    ¬ Nonempty (p.machine.InfiniteRun p.entry s) := by
  obtain ⟨_, _, h⟩ := lower_pure (.par identity identity) (.par identity_pure identity_pure)
    γ (PUnit.unit, x)
  exact SilentReturn.noInfinite h s

private def storeAndLoad : Parallel.Derivation Instr Γ (.snoc β word)
    (.par (.op (.store false) (.bv 0)) (.op (.load true) .unit) : LetParIter.Tm Unit Instr 2)
    (product .unit word) :=
  .par (.op .bv) (.op .unit)

example (x : Nat) :
    (lower (.let₁ identity storeAndLoad) γ (PUnit.unit, x)).completed =
      (lower (Typing.instantiate storeAndLoad identity) γ (PUnit.unit, x)).completed := by
  obtain ⟨a, _, h⟩ := lower_pure identity identity_pure γ (PUnit.unit, x)
  exact completed_lower_letBeta identity storeAndLoad γ (PUnit.unit, x) (a := a) h

private abbrev oneUnit : BoundCtx SCType 1 := .snoc .nil .unit

private def duplicate : Parallel.Derivation Instr Γ oneUnit
    (.let₁ .unit (.par (.bv 1) (.bv 0)) : LetParIter.Tm Unit Instr 1)
    (product .unit .unit) :=
  .let₁ .unit (.par .bv .bv)

private def unitImage (i : Fin 1) : LetParIter.Tm Unit Instr 0 :=
  Fin.cases .unit Fin.elim0 i

private def immediate : Subst (Γ := Γ) oneUnit .nil unitImage :=
  Fin.cases .unit (fun i => Fin.elim0 i)

example :
    lower (Typing.bsubst immediate duplicate) γ PUnit.unit =
      lower duplicate γ (PUnit.unit, ()) := by
  apply lower_bsubst_returning duplicate immediate γ PUnit.unit (PUnit.unit, ())
  intro i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  rfl

private def delayed : Parallel.Derivation Instr Γ .nil
    (.let₁ .unit .unit : LetParIter.Tm Unit Instr 0) Silmaril.unit :=
  .let₁ .unit .unit

private def variableUnit : Parallel.Derivation Instr Γ oneUnit
    (.bv 0 : LetParIter.Tm Unit Instr 1) Silmaril.unit :=
  .bv

-- Opening a variable with a total silent image can add a real machine step.
example : lower (Typing.instantiate variableUnit delayed) γ PUnit.unit ≠
    lower variableUnit γ (PUnit.unit, ()) := by
  intro eq
  have inspect := congrArg (fun p : Lowered Unit => (p.machine.inspect p.entry).isLeft) eq
  cases inspect

example : ¬ Parallel.Pure (⊥ : Bool)
    (.iter rfl (.bv 0) (.inr LetParIter.hasCase (.bv 0)) : LetParIter.Tm Unit Instr 1) := by
  intro pureLoop
  cases pureLoop
