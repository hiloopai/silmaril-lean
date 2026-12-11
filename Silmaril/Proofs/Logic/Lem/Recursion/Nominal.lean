module

public import Silmaril.Logic.Lem.Recursion.Nominal.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Nominal.Proofs

open Core

variable {H : Datatype.Header} {G : Datatype.Group H} {I : TypeModel}
  (h : G.Realizes I) (ν : Datatype.Sizes H.lengths) (δ : TyEnv H.params)

theorem occurs_all (P : Node (I := I) ν δ → Prop) (child : Node (I := I) ν δ) (a : Datatype.Field H)
    (v : Val δ (a.type ν)) (atChild : Occurs ν δ child a v)
    (all : Datatype.Field.All ν δ (fun i x => P ⟨i, x⟩) a v) : P child := by
  induction a with
  | atom => exact atChild.elim
  | member i => exact atChild.symm ▸ all
  | prod a b left right =>
    exact atChild.elim (fun hl => left v.1 hl all.1) (fun hr => right v.2 hr all.2)
  | list a ih =>
    obtain ⟨x, hx, below⟩ := atChild
    exact ih x below (all x hx)

theorem child_wf : WellFounded (Child h ν δ) := by
  constructor
  rintro ⟨i, x⟩
  refine h.inductionOn ν δ (fun i x => Acc (Child h ν δ) ⟨i, x⟩) ?_ i x
  intro i c xs ih
  constructor
  intro child sub
  obtain ⟨j, hj⟩ := (child_make h ν δ child i c xs).mp sub
  exact occurs_all ν δ (Acc (Child h ν δ)) child _ _ hj (ih j)

end Silmaril.Logic.Lem.Recursion.Nominal.Proofs
