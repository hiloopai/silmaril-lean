module

public import Silmaril.SSA.Krishnaswami.Thread.Tok.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Total.Thms

/-!
# Inhaling half of a cell containing a name

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-issues.md` §4.
See NOTICES/KrishnaswamiSSA. The following instance and proofs are new.
We use the original finite map and rational permission algebra. All
cells in the example have the held flag off and a name as agreement data.
-/

@[expose] public section

namespace Silmaril.SSA.FractionalInhale

open _root_.SSA _root_.SSA.Nom
open scoped Pointwise

abbrev Heap (A : Type) := FMap A (LCell A)

variable {A : Type} [DecidableEq A]

def halfCell (m : A) : LCell A := ⟨1/2, false, m, by norm_num, by norm_num⟩

def half (l m : A) : Heap A := FMap.single l (halfCell m)

def whole (l m : A) : Heap A := FMap.single l (LCell.full false m)

theorem smul_half (π : FinPerm A) (l m : A) : π • half l m = half (π l) (π m) :=
  FMap.smul_single π l (halfCell m)

/-- The argument to inhale specifies the address but leaves the payload as a witness. -/
def request (l : A) : Fam A A (Heap A) where
  sat m := {half l m}
  fs := ⟨{l}, fun π hπ m => by
    rw [Set.smul_set_singleton, smul_half, hπ l (by simp)]
    rfl⟩

end Silmaril.SSA.FractionalInhale
