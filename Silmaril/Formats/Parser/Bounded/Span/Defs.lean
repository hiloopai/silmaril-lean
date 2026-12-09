module

public import Silmaril.Formats.Parser.Bounded.Thms
public import Silmaril.Formats.Parser.Refinement.Defs

@[expose] public section

/-!
# Witness spans of bounded parser families

This module connects the verdict core `Silmaril.Formats.Parser.Bounded` to the
support-bounded witness spans `BoundedSpan` and `ExactSpan` of
`Silmaril.Formats.Parser.Refinement.Defs`.  It reuses them rather than adding
a second witness API.

The two layers answer different questions:

* A `Family` is executable and indexed.  Each level returns one of four
  verdicts, and a certified rejection carries a negative fact (no intended
  AST) that a span cannot state.  Its support is an AST-level relation; it
  records no derivation data.
* A `BoundedSpan R` is a single, proof-relevant witness object with support
  inside `R`; an `ExactSpan R` has support equal to `R`.  It has no verdicts,
  budget or index.

The bridge goes one way.  Every level gives a `BoundedSpan` of the intended
relation, whose witnesses are the level's successful (input, AST) pairs
(`levelSpan`), so the canonical terminal map of `BoundedSpan` applies to it.
An ordered family gives a functor into `BoundedSpan` (`OrderedFamily.spanFunctor`).
The union of levels gives an `ExactSpan` only under the explicit hypothesis
`Family.Exhaustive` (`Family.exactSpan`).

A `CSTFamily` goes the other way: an indexed family of witness spans that are
already bounded, such as a located CST, erased to the support lattice.
-/

namespace Silmaril.Formats.Parser.Bounded

open CategoryTheory
open Silmaril.Formats.Parser

universe u v

variable {S A : Type u} {I : Type v}

namespace Family

variable (F : Family S I A)

/-- Level `i` as a witness span bounded by the intended relation.  Its witnesses
are the level's successful (input, AST) pairs. -/
def levelSpan (i : I) : BoundedSpan F.intended :=
  ⟨ParseCST.ofRel (F.support i).rel, by
    rw [ParseCST.support_ofRel]; exact F.support_le_intended i⟩

/-- Under the explicit exhaustion hypothesis, the union of all levels is an exact span. -/
def exactSpan (h : F.Exhaustive) : ExactSpan F.intended :=
  ⟨ParseCST.ofRel (⨆ i, F.support i).rel, by
    rw [ParseCST.support_ofRel, F.iSup_support_eq_intended_iff.mpr h]; rfl⟩

end Family

namespace OrderedFamily

variable [Preorder I] (F : OrderedFamily S I A)

/-- The supports of an ordered family as a functor into the fixed-endpoint lattice. -/
def supportFunctor : I ⥤ FixedAST S A :=
  Monotone.functor (f := F.toFamily.support) F.support_mono

/-- The levels of an ordered family as a diagram of bounded witness spans. -/
def spanFunctor : I ⥤ BoundedSpan F.intended where
  obj i := F.toFamily.levelSpan i
  map h := ParseCST.ofRelMap (F.support_mono (leOfHom h))
  map_id _ := ParseCST.hom_ofRel_ext _ _
  map_comp _ _ := ParseCST.hom_ofRel_ext _ _

end OrderedFamily

/-- An indexed diagram of witness spans, each with support bounded by `R`. -/
abbrev CSTFamily (R : S → A → Prop) (I : Type v) [Preorder I] := I ⥤ BoundedSpan R

namespace CSTFamily

variable [Preorder I] {R : S → A → Prop} (X : CSTFamily R I)

/-- Erase witnesses: the support of each span, in the fixed-endpoint lattice. -/
def supportFunctor : I ⥤ FixedAST S A where
  obj i := FixedAST.of (ParseCST.support (X.obj i).span)
  map f := homOfLE (ParseCST.support_mono (X.map f))

end CSTFamily

end Silmaril.Formats.Parser.Bounded
