module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Thms
public import Silmaril.Logic.Lem.CrossTarget.Compound.Library.Thms
public import Silmaril.Logic.Lem.CrossTarget.Compound.Variants
public import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Defs

/-! # Comparing the selected word operations in two independent links -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Agreement.Selected
open Core CrossTarget Elaboration

variable {ss : Sources} (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle ss)
  (types : (world hol).types = (world isa).types) (size : hol.prepared.size = isa.prepared.size)

/-- A field operator with unrestricted endpoints cannot be paired on arbitrary widths. -/
def word? (e : Symbol) : Option (Compound.Registered (world hol) (world isa) e.key) :=
  if ok : supplied hol e ∧ supplied isa e ∧ e ≠ .extract ∧ e ≠ .update then
    have bound : ∀ δ, e.FieldBound (Standard.wordProfile hol.prepared.size) δ := by
      intro δ
      cases e <;> first | exact trivial | exact (ok.2.2.1 rfl).elim | exact (ok.2.2.2 rfl).elim
    Compound.registered? (reductOf hol isa types size) e.key ⟨e, ⟨ok.1, ok.2.1, bound⟩, rfl⟩
  else none

/-- Actual typed obligations, including polymorphic lemmas. -/
structure Match (k : Key) where
  left : Shallow.NamedObligation hol.development k
  right : Shallow.NamedObligation isa.development k
  aligned : Compound.Aligned types left.claim.sentence right.claim.sentence

open Directives

def nullOnly (w : World) : Inline.Rules w.frag := fun s c =>
  if w.observe s c matches .definition ["List","null"] then Refactoring.Imports.preferred w s c else none

theorem null_eq (w : World) : @Inline.Rules.Agrees _ w.types (nullOnly w) w.runtime := by
  intro s c body h
  unfold nullOnly at h
  split at h <;> first | exact Refactoring.Imports.preferred_agrees w _ _ _ h | cases h

/-- After renaming common symbols to the Isabelle side, expand only
its verified List.null alternative, leaving all other operators intact. -/
def nullRules (l r : World) : Inline.Rules (l.frag.sum r.frag)
  | _, .inl _ => none
  | s, .inr b => (nullOnly r s b).map (Term.map Hom.right)

def nullForm (l r : World) (s : Sentence (l.frag.sum r.frag)) :=
  (Linker.beta (Inline.expand (nullRules l r).templates s.body)).close

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected
