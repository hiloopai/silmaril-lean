module

public import Silmaril.Logic.Lem.Library.Word.Link

/-! # Word interpretation in prepared datatype tables -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word

open Core

/-- Only the existing nominal type operators need to be preserved when
preparing datatype carriers over a word profile. -/
structure Profile.Realizes (P : Profile) (D : TypeModel) : Prop where
  scalars : Scalar.Realizes D
  fixedTypes : Numbers.FixedTypes.Realizes D
  word : D.interpret wordHead = (P.extend .unit).interpret wordHead
  witness : D.interpret itselfHead = (P.extend .unit).interpret itselfHead
  widths : ∀ name n, P.lookup name = some n →
    D.interpret (Scalar.head ["Machine_word"] name) = fun _ _ => index n

theorem Profile.realizes_types (P : Profile) (D : TypeModel) : P.Realizes (P.types D) :=
  ⟨Scalar.realizes_types _, Numbers.FixedTypes.realizes_types _, rfl, rfl, P.index_operator D⟩

theorem Profile.Realizes.eq_extend {P : Profile} {D : TypeModel} (h : P.Realizes D) :
    P.extend D = D := by
  refine congrArg TypeModel.mk (funext fun c => ?_)
  split <;> first | rfl | exact h.word.symm | exact h.witness.symm |
    (split <;> first | rfl | exact (h.widths _ _ ‹_›).symm)

theorem Profile.Realizes.eq_types {P : Profile} {D : TypeModel} (h : P.Realizes D) : P.types D = D :=
  (congrArg Numbers.FixedTypes.types h.eq_extend).trans (h.fixedTypes.eq_types h.scalars)

def adapterAt (b : Backend) (P : Profile) {D : TypeModel} (h : P.Realizes D) :
    Elaboration.Adapter (rules b P D) D :=
  cast (congrArg (Elaboration.Adapter (rules b P D)) h.eq_types) (adapter b P D)

end Silmaril.Logic.Lem.Library.Word
