module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Union

/-! # Installation readers and the exact contracts they certify -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Elaboration

/-- The callback sees the actual incoming world, type model and transition.
No semantic assertion is made on a decline. -/
structure Bundle (r : Option Rules) (D : Core.TypeModel) where
  contract : Contract
  law : Contract.Law contract
  install : InstallReaderAt law r D

namespace Bundle
variable {r : Option Rules} {D : Core.TypeModel} {P : Profile} {A : Alignment P}

def ofInstall {C : Contract} {L : Contract.Law C} (check : InstallReaderAt L r D) : Bundle r D :=
  ⟨C, L, check⟩

def ofReader (R : Reader A r) (D : Core.TypeModel) : Bundle r D :=
  ⟨P.install, A.install, InstallReader.atTypes R.install D⟩

/-- Disjunction of authorizations, with the corresponding proof about
the same operand trees. The second callback runs only on a decline. -/
def union (x y : Bundle r D) : Bundle r D :=
  ⟨Contract.union x.contract y.contract, Contract.Law.union x.law y.law, InstallReaderAt.union x.install y.install⟩

/-- A cheap syntactic filter can only narrow automatic coverage. -/
def restrict (x : Bundle r D) (handles : Surface.DeclNode → Bool) : Bundle r D :=
  { x with install := fun {_ _ d _} hr hd i => if handles d.val then x.install hr hd i else none }

theorem union_isSome (x y : Bundle r D) {w s d p} (hr : w.rules = r) (hd : w.types = D)
    (i : CheckedInstallation w s d p) :
    ((x.union y).install hr hd i).isSome ↔ (x.install hr hd i).isSome ∨ (y.install hr hd i).isSome :=
  InstallReaderAt.union_isSome x.install y.install hr hd i

end Bundle
end Silmaril.Logic.Lem.Reconstruction.Whole
