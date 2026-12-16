module

public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms
public import Mathlib.Order.Filter.Germ.Basic

/-!
# Reduced powers of indexed Elgot Freyd categories

A new construction for Neel Krishnaswami's interface in `ssa-v2`,
`notes/proofs.md` §1.1. See `NOTICES/KrishnaswamiSSA`.
The filter identifies computations that agree on a large set of indices.
Each comparison at an index is equality over the **entire** context.
-/

@[expose] public section

namespace Silmaril.SSA.SameBaseConsequence

open CategoryTheory Filter
open _root_.SSA (IndexedElgotFreyd Distributive)

universe u v w i
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {J : Type i} (l : Filter J) (E : IndexedElgotFreyd.{w} V)

/-- Lift the computations and all effect operations through Mathlib germs.
Pure maps are constant. No ultrafilter or choice of representatives is needed. -/
def reducedPower : IndexedElgotFreyd.{max i w} V where
  Hom Δ A := Germ l (E.Hom Δ A)
  reidx h := Germ.map (E.reidx h)
  pure h := Germ.const (E.pure h)
  bind := Germ.map₂ E.bind
  case := Germ.map₂ E.case
  abort := Germ.const E.abort
  iter := Germ.map E.iter
  reidx_id a := Germ.inductionOn a fun _ => Germ.coe_eq.mpr (.of_forall fun _ => E.reidx_id _)
  reidx_comp _ _ a := Germ.inductionOn a fun _ => Germ.coe_eq.mpr (.of_forall fun _ => E.reidx_comp _ _ _)
  reidx_pure _ _ := Germ.coe_eq.mpr (.of_forall fun _ => E.reidx_pure _ _)
  pure_bind _ a := Germ.inductionOn a fun _ => Germ.coe_eq.mpr (.of_forall fun _ => E.pure_bind _ _)
  bind_pure a := Germ.inductionOn a fun _ => Germ.coe_eq.mpr (.of_forall fun _ => E.bind_pure _)
  bind_assoc a b c := Germ.inductionOn₃ a b c fun _ _ _ =>
    Germ.coe_eq.mpr (.of_forall fun _ => E.bind_assoc _ _ _)
  reidx_bind _ a b := Germ.inductionOn₂ a b fun _ _ =>
    Germ.coe_eq.mpr (.of_forall fun _ => E.reidx_bind _ _ _)
  inl_case a b := Germ.inductionOn₂ a b fun _ _ => Germ.coe_eq.mpr (.of_forall fun _ => E.inl_case _ _)
  inr_case a b := Germ.inductionOn₂ a b fun _ _ => Germ.coe_eq.mpr (.of_forall fun _ => E.inr_case _ _)
  case_ext {_ _ _ _ a b} := Germ.inductionOn₂ a b fun _ _ hl hr =>
    Germ.coe_eq.mpr (((Germ.coe_eq.mp hl).and (Germ.coe_eq.mp hr)).mono fun _ h => E.case_ext h.1 h.2)
  abort_ext a b := Germ.inductionOn₂ a b fun _ _ => Germ.coe_eq.mpr (.of_forall fun _ => E.abort_ext _ _)
  reidx_iter _ a := Germ.inductionOn a fun _ => Germ.coe_eq.mpr (.of_forall fun _ => E.reidx_iter _ _)
  iter_fix a := Germ.inductionOn a fun _ => Germ.coe_eq.mpr (.of_forall fun _ => E.iter_fix _)
  iter_bind a b := Germ.inductionOn₂ a b fun _ _ => Germ.coe_eq.mpr (.of_forall fun _ => E.iter_bind _ _)
  iter_codiag a := Germ.inductionOn a fun _ => Germ.coe_eq.mpr (.of_forall fun _ => E.iter_codiag _)
  iter_unif h a b := Germ.inductionOn₂ a b fun _ _ he =>
    Germ.coe_eq.mpr ((Germ.coe_eq.mp he).mono fun _ e => E.iter_unif h _ _ e)

end Silmaril.SSA.SameBaseConsequence
