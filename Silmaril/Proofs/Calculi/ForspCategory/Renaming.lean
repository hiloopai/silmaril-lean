module

public import Silmaril.Calculi.ForspCategory.Defs
public import Silmaril.Calculi.ForspMaps.Thms

public section
namespace Silmaril.Calculi.ForspCategory.Proofs

open Forsp

variable {S D P W S' D' P' W' : Type} {q : S} {q' : S'}

theorem balanced_map (m : Map S D P W S' D' P' W') (hi : Function.Injective m.sym)
    (hq : m.sym q = q') {xs : List (Obj S D P)} (hx : Balanced q xs) :
    Balanced q' (xs.map m.obj) := by
  subst q'
  induction hx with
  | nil => exact .nil
  | quote _ ih => exact .quote ih
  | @word v _ hv _ ih =>
    refine .word ?_ ih
    cases v with
    | sym x => exact fun h => hv (congrArg Obj.sym (hi (Obj.sym.inj h)))
    | nil | data | prim | pair | closure => intro h; cases h

end Silmaril.Calculi.ForspCategory.Proofs
