module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Read
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Relations
public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Whole.Thms

/-! # Declaration rules which cannot shadow Standard headers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Supplement
open Elaboration

def header : Surface.DeclNode → Bool
  | .types .. | .spec .. | .value (.plain ..) => true
  | _ => false

/-- A forward component alone cannot transfer inversion lemmas. Require
the converse on the actual frames and publication of a header job.
Premise evidence is unnecessary for datatype and numeric inversion. -/
def PreservesHeaders (base r : Rules) : Prop :=
  ∀ w s (d : Surface.Decl) pub v, header d.val →
    (r.declaration w s d pub v ∨ ∃ cs, r.declarationStep w s d pub v cs) →
    base.declaration w s d pub v ∨ ∃ cs, base.declarationStep w s d pub v cs

theorem PreservesHeaders.refl (r : Rules) : PreservesHeaders r r :=
  fun _ _ _ _ _ _ => id

theorem PreservesHeaders.trans {a b c : Rules} (l : PreservesHeaders a b) (r : PreservesHeaders b c) :
    PreservesHeaders a c :=
  fun w s d pub v h ok => l w s d pub v h (r w s d pub v h ok)

end Silmaril.Logic.Lem.Reconstruction.Whole.Supplement
