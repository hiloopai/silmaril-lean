module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Thms
public import Silmaril.Logic.Lem.CrossTarget.Compound.Library.Thms
public import Silmaril.Logic.Lem.CrossTarget.Compound.Variants
public import Silmaril.Logic.Lem.Directives.Refactoring.Imports.Defs
import Silmaril.Proofs.Logic.Lem.Library.Word.Agreement.Selected.Values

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

theorem saved {l r : World} {s : Scheme} {types : l.types = r.types} {x : Body l.frag s} {y : Body r.frag s}
    {a : l.frag.Const s} {b : r.frag.Const s}
    (left : ∀ δ, l.runtime s a δ = @Term.value _ l.types _ _ l.runtime x δ)
    (right : ∀ δ, r.runtime s b δ = @Term.value _ r.types _ _ r.runtime y δ)
    (h : Compound.Agree types x y) : HEq (l.runtime s a) (r.runtime s b) :=
  Proofs.saved left right h

/-- The key selects two saved bodies. The comparison checks the complete
scheme and all actual symbols, including generated dictionary bindings. -/
def method? {l r : World} (types : l.types = r.types) (ps : List (Compound.Pair l r))
    (k : Key) (passes := 0) (keep : List Key := []) : Option (Compound.Registered l r k) := do
  let ⟨s, a, ha, x, hx⟩ ← l.bodyAt k
  let ⟨t, b, hb, y, hy⟩ ← r.bodyAt k
  if eq : t = s then (by
    subst t
    exact (Compound.term? ps types x y passes keep).map fun h =>
      ⟨⟨s, a, b, saved hx hy h.down⟩, ha, hb⟩)
  else none

/-- Actual typed obligations, including polymorphic lemmas. -/
structure Match (k : Key) where
  left : Shallow.NamedObligation hol.development k
  right : Shallow.NamedObligation isa.development k
  aligned : Compound.Aligned types left.claim.sentence right.claim.sentence

open Directives

/-- After renaming common symbols to the Isabelle side, expand only
its verified List.null alternative, leaving all other operators intact. -/
def nullRules (l r : World) : Inline.Rules (l.frag.sum r.frag)
  | _, .inl _ => none
  | s, .inr b =>
    if r.observe s b matches .definition ["List","null"] then
      (Refactoring.Imports.preferred r s b).map (Term.map Hom.right)
    else none

def nullForm (l r : World) (s : Sentence (l.frag.sum r.frag)) :=
  (Linker.beta (Inline.expand (nullRules l r).templates s.body)).close

end Silmaril.Logic.Lem.Library.Word.Agreement.Selected
