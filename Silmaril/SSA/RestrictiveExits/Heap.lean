module

public import Silmaril.SSA.RestrictiveExits.Thms

/-! # Restrictive clients on Neel Krishnaswami’s standard heap -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.RestrictiveExits

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Conservativity
open scoped ProdAlg

namespace Cell

open _root_.SSA.Std

abbrev ctx : Ctx sig := [.base .loc]
abbrev ret : sig.LTy := .arr .unit
abbrev loc : Tm sig .pure ctx (.base .loc) := .var .z
abbrev zero : Tm sig .pure ctx (.base .val) := Tm.pop (S := sig) (.num 0) .unit

def cell : CAssn (thr ℕ) ctx := liftA (thr ℕ) (pt loc zero)

def done : LTyR (thr ℕ).parts ctx ret := .arr _ .emp .none

def dispose : Reg sig ctx ret := .op .free loc (.app .stoup .unit)

/-- Introduce a product redex and another stoup binding under the free. -/
def expanded : Reg sig ctx ret :=
  .op .free loc (.slet .stoup (.app (.fst (.pair .stoup .stoup)) .unit))

/-- Overapproximate the standard read postcondition while retaining its exact
precondition and its machine. The new postcondition admits the empty heap. -/
def loose : Specs (model ℕ) where
  sp
    | .read => { readSpec with post := fun _ _ _ => Set.univ, post_smul := fun _ _ _ _ _ _ => trivial }
    | .write => writeSpec
    | .alloc => allocSpec
    | .free => freeSpec
    | .ch => chSpec
  fresh := (specs ℕ).fresh
  ax := (specs ℕ).ax

def peek : Reg sig ctx ret := .op .read loc (.app .stoup .unit)

def keep : LTyR (thr ℕ).parts ctx ret := .arr _ cell.wk .one

end Cell

end Silmaril.SSA.RestrictiveExits
