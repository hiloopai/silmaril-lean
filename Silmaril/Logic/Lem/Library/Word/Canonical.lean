module

public import Silmaril.Logic.Lem.Library.Word.SequenceLogic
public import Silmaril.Logic.Lem.Library.Word.RepresentationLaws
public import Silmaril.Logic.Lem.Library.Word.Prepared
public import Silmaril.Logic.Lem.Library.Word.Dimension

/-! # Comparing the two word carriers in a shared Lem type table -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Representation
open Core

variable {D : TypeModel} (s : Shapes D)

abbrev Shapes.normalized (l : Option Nat) :=
  {v : @Val 0 D Fin.elim0 bitSequence //
    (s.iso.symm v).len = l ∧ (s.iso.symm v).clean = s.iso.symm v}

def Shapes.canonical (l : Option Nat) : s.normalized l ≃ BitSeq.Canonical l :=
  Equiv.subtypeEquiv s.iso.symm (fun _ => Iff.rfl)

/-- Only type-carrier facts are required. The left side retains the length
and restricts redundant sign bits. The right side is a nominal mword. -/
def Shapes.machine {P : Profile} (kept : P.Realizes D) {name n}
    (found : P.lookup name = some n) :
    s.normalized (some n) ≃ @Val 0 D Fin.elim0 (mword (indexTy name)) :=
  let width := P.word_width D found Fin.elim0
  let table := congrArg (fun T => @Val 0 T Fin.elim0 (mword (indexTy name))) kept.eq_types
  ((s.canonical _).trans (BitSeq.machineEquiv (P.lookup_some found).2.1)).trans
    (Equiv.cast (width.symm.trans table))

end Silmaril.Logic.Lem.Library.Word.Representation
