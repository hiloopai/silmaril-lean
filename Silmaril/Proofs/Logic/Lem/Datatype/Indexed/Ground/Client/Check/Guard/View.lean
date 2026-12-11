module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Guard.Payload
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Client.Check.Guard.Payload
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Client.Programs
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Client.Transport

/-! # A tag is total. Its payload selector only needs to commute on a hit. -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Guard.Proofs
open Core Adapter Elaboration

private theorem test_eval {D : TypeModel} {F : Fragment} {M : @Model D F}
    (b : Focus D 0) (f : Includes M b) {d} {Γ : Ctx 0 d} (ρ : Env Fin.elim0 Γ) (x : Value D b.self) :
    (show Bool from run M (b.useOp f .test) ρ x) = tagAt b x := by
  have e := Client.Proofs.isTag_eval (Γ := fun _ : Fin 1 => b.self) f (fun _ => x) (.var 0)
  exact e

variable {w v : World} {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {P : Plan heads} {L : Labels G heads} {F : Fields P L}
  (same : Agrees H.old v.types w.types) (h : L.Realizes w.types) (r : F.group.Realizes v.types)
  (k : P.header.Index) (c : F.group.Tag k)
  (f : Includes w.runtime (indexed h k c)) (g : Includes v.runtime (regular r k c))
  {d : Nat} (Γ : Context w.types v.types d)
local notation "A" => indexed h k c
local notation "B" => regular r k c
local notation "T" => object same h r k

theorem tag :
    Elaborates w v Γ ((T).arr .bool) (.global (tagRef A f)) (.global (tagRef B g)) := by
  refine ⟨⟨(A).useOp f .test, (B).useOp g .test, fun ρ => funext fun x => ?_⟩, ?_, ?_⟩
  change run v.runtime ((B).useOp g .test) ρ ((T).back.symm x) = run w.runtime ((A).useOp f .test) (Γ.env ρ) x
  exact (test_eval B g ρ _).trans ((Client.Proofs.tag same h r k c _).symm.trans
    ((congrArg (tagAt A) ((T).back.apply_symm_apply x)).trans (test_eval A f (Γ.env ρ) x).symm))
  all_goals simp only [Focus.useOp, tagRef, Term.erase]

theorem select {ps : List (Tree v d)} {s t}
    (arg : Under Γ T ps s t) (guarded : Covered (.app (.global (tagRef B g)) t) ps) :
    Under Γ (Types.payload (field same h r k c)) ps
      (.app (.global (selectorRef A f)) s) (.app (.global (selectorRef B g)) t) := by
  obtain ⟨x, y, rfl, rfl, ex⟩ := arg
  let u := (selectorRef A f).term (Γ := Γ.src) (selector_type A f)
  let z := (selectorRef B g).term (Γ := Γ.dst) (selector_type B g)
  refine ⟨.app u x, .app z y, congrArg (Linked.app · _) (Ref.erase_term ..),
    congrArg (Linked.app · _) (Ref.erase_term ..), fun ρ known => ?_⟩
  have ok : run v.runtime (isTag B g y) ρ = true := Holds.eval (guarded.holds known)
  have hit := (Client.Proofs.isTag_eval g ρ y).symm.trans ok
  change (Types.payload (field same h r k c)).back (run v.runtime z ρ (run v.runtime y ρ)) = run w.runtime u (Γ.env ρ) (run w.runtime x (Γ.env ρ))
  unfold u z
  erw [select_eval, select_eval, ← ex ρ known, encode_back]
  exact congrArg (@Payload.encode _ w.types Fin.elim0 _ _) (funext fun j => Client.Proofs.project same h r k c _ j hit)

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Guard.Proofs
