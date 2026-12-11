module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Operations
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Library

/-! # Transport under ground type substitution -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Proofs
open Core Adapter
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {P : Plan heads} {L : Labels G heads} {F : Fields P L} {D J : TypeModel}
  (same : Agrees H.old J D) (h : L.Realizes D) (r : F.group.Realizes J)

theorem routed_eq {p : TypeCtor} {x : Point p} {s} {a : Label heads p s} {f : Field P.header}
    (m : Route P x a f) (v : Value J (f.type anchor)) :
    routed same h r m v = fieldBack same anchor Fin.elim0 h r m v := by
  induction m with
  | atom => rfl
  | child => rfl
  | prod a b left right => exact Prod.ext (left v.1) (right v.2)
  | @list _ _ f a ih =>
    change List.map (routed same h r a) v =
      List.map (a.align same anchor Fin.elim0) (List.map (Field.mapChildren anchor Fin.elim0 (back same anchor Fin.elim0 h r) f) v)
    exact (congrArg (fun u => List.map u v) (funext ih)).trans (List.map_map ..).symm

variable (k : P.header.Index) (c : F.group.Tag k)
local notation "A" => indexed h k c
local notation "B" => regular r k c
local notation "T" => object same h r k

local notation "ea" => Focus.self_carrier A Fin.elim0
local notation "eb" => Focus.self_carrier B Fin.elim0
local notation "fold" => back same anchor Fin.elim0 h r k
local notation "atSite" => P.inst D k
local notation "mkA" => h.make (P.origin k) atSite (P.tags G k c)
local notation "mkB" => r.make anchor Fin.elim0 k c

theorem build (ys : @Curried.Args _ J _ Fin.elim0 (B).arg) :
    (T).back ((B).build Fin.elim0 ys) = (A).build Fin.elim0 (fun j => (field same h r k c j).back (ys j)) := by
  let zs := fun j => fieldCast B j (ys j)
  apply congrArg (cast (ea).symm)
  refine (congrArg fold ((Equiv.cast eb).apply_symm_apply (mkB zs))).trans ?_
  refine (back_make same anchor Fin.elim0 h r k c zs).trans (congrArg mkA (funext fun j => ?_))
  exact (routed_eq same h r _ _).symm.trans ((fieldCast A j).apply_symm_apply _).symm

theorem tag (v : Value J (B).self) : tagAt A ((T).back v) = tagAt B v :=
  (congrArg (h.test _ atSite (P.tags G k c)) ((Equiv.cast ea).apply_symm_apply (fold (cast eb v)))).trans
    (test same anchor Fin.elim0 h r k c _)

theorem project (v : Value J (B).self) (j : (B).Slot)
    (hit : tagAt B v = true) :
    (field same h r k c j).back ((B).project Fin.elim0 v j) = (A).project Fin.elim0 ((T).back v) j := by
  let ys := r.select anchor Fin.elim0 k c (cast eb v)
  apply congrArg (fieldCast A j).symm
  refine (congrArg (routed same h r (F.route k c j)) ((fieldCast B j).apply_symm_apply (ys j))).trans ?_
  refine (routed_eq same h r _ _).trans ((congrFun (select same anchor Fin.elim0 h r k c _ hit).symm j).trans ?_)
  exact congrArg (fun u => h.select _ atSite (P.tags G k c) u j)
    ((Equiv.cast ea).apply_symm_apply _).symm

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Proofs
