module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Thms

/-! # Testing capture in the linked substitution, even on a value -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10
open Core Elaboration

abbrev Name (T : TypeModel) := @Val _ T Fin.elim0 str
variable {w : World} (z : Symbols w)

abbrev variableOf : Name w.types → Value w.types := z.var.value Fin.elim0
abbrev lambda : Name w.types → Value w.types → Value w.types := z.lam.value Fin.elim0
abbrev applyTerm : Value w.types → Value w.types → Value w.types := z.app.value Fin.elim0
abbrev substitute : Value w.types → Name w.types → Value w.types → Value w.types := z.subst.value Fin.elim0
abbrev valueTest : Value w.types → Bool := z.isVal.value Fin.elim0

/-- Necessary laws for free variables and capture-avoiding substitution
of a value. No condition on the behavior of substitution on closed terms. -/
def PreservesFree (f : @Val _ w.types Fin.elim0 substitution := substitute z) : Prop :=
  ∃ free : Name w.types → Value w.types → Prop,
    (∀ x y, free x (variableOf z y) ↔ x = y) ∧
    (∀ x y a, free x (lambda z y a) ↔ x ≠ y ∧ free x a) ∧
    ∀ u a x y, valueTest z u → free x a → free y u → free y (f u x a)

def Captures (x y : Name w.types) : Prop :=
  let u := lambda z x (variableOf z y)
  x ≠ y ∧ valueTest z u = true ∧
    substitute z u x (lambda z y (variableOf z x)) = lambda z y u

variable {t : Surface.Target} {p : Standard.Prepared t} {fs : List Surface.File}
  {b : DevelopmentWith (rules p) p.types fs} (a : Site p b)

theorem Site.scalars : Library.Scalar.Realizes b.world.types := b.files.extension.types_eq.symm ▸ p.scalars

def byte (c : UInt8) : Name b.world.types := cast (strings (Site.scalars (b := b))).symm [c]

/-- Compute only the named operations on finite values. A positive
result includes the actual symbols and the counterexample. -/
def Site.capture? : Option {z : Symbols b.world // Captures z (byte (b := b) 120) (byte (b := b) 121)} := do
  let z ← symbols? b.world
  letI := termEq (Site.scalars (b := b)) a.old a.constructors.layout
  letI : DecidableEq (Name b.world.types) := Execute.nameEq b.world (Site.scalars (b := b))
  letI (x y : Name b.world.types) : Decidable (Captures z x y) := by dsimp only [Captures]; infer_instance
  if h : Captures z (byte (b := b) 120) (byte (b := b) 121) then return ⟨z, h⟩ else none

end Silmaril.Logic.Lem.Recursion.Examples.Out10
