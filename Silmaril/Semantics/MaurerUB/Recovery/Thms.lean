module

public import Silmaril.Semantics.MaurerUB.Recovery.Defs
public import Silmaril.Semantics.MaurerUB.Category.Thms
import Silmaril.Proofs.Semantics.MaurerUB.Recovery

/-! Literal object round trips for both total embeddings. -/

@[expose] public section

namespace Silmaril.Semantics.MaurerUB

open CategoryTheory
universe u

namespace Computer

@[simp] theorem recover_total (T : MaurerMachine.Computer.{u}) :
    (total T).recover (total_defined T) = T :=
  congrArg (fun O => { T with O := O }) (Proofs.Semantics.MaurerUB.recover_ops T)

theorem total_injective : Function.Injective total.{u} := by
  intro C D h
  have e : (⟨total C, total_defined C⟩ : {C // C.Defined}) = ⟨total D, total_defined D⟩ := Subtype.ext h
  simpa using congrArg (fun x => x.val.recover x.property) e

variable (C : Computer.{u}) (h : C.Defined)

theorem eval_spec (o : C.Op) (s : C.State) : some (C.eval h o s) = C.step o s :=
  Option.some_get _

theorem recoverOp_surjective : Function.Surjective (C.recoverOp h) :=
  fun ⟨_, o, e⟩ => ⟨o, Subtype.ext e⟩

theorem recoverOp_eq_iff (o p : C.Op) :
    C.recoverOp h o = C.recoverOp h p ↔ C.step o = C.step p := by
  rw [Subtype.ext_iff]
  change C.eval h o = C.eval h p ↔ C.step o = C.step p
  simp only [funext_iff, ← C.eval_spec h, Option.some.injEq]

/-- Recovery has a canonical strict projection, even with duplicate identities. -/
def projection : C ⟶ total (C.recover h) :=
  ⟨id, C.recoverOp h, fun o s => (congrFun Option.map_id _).trans (C.eval_spec h o s).symm⟩

/-- The reverse round trip needs distinct operation functions. -/
noncomputable def recoverEquiv (inj : Function.Injective C.step) : C.Op ≃ (C.recover h).Op :=
  Equiv.ofBijective (C.recoverOp h)
    ⟨fun _ _ e => inj ((C.recoverOp_eq_iff h _ _).mp e), C.recoverOp_surjective h⟩

noncomputable def recoverIso (inj : Function.Injective C.step) : C ≅ total (C.recover h) :=
  let e := C.recoverEquiv h inj
  { hom := C.projection h
    inv := ⟨id, e.symm, fun o s =>
      (congrArg (fun k => some (k.val s)) (e.apply_symm_apply o).symm).trans
        (C.eval_spec h (e.symm o) s)⟩
    hom_inv_id := Hom.ext rfl (funext e.symm_apply_apply)
    inv_hom_id := Hom.ext rfl (funext e.apply_symm_apply) }

end Computer

namespace Machine

@[simp] theorem recover_total (T : MaurerMachine.Machine.{u}) :
    (total T).recover (Computer.total_defined T.computer) = T :=
  Proofs.Semantics.MaurerUB.recover_machine T

theorem total_injective : Function.Injective total.{u} := by
  intro H K h
  have e : (⟨total H, Computer.total_defined H.computer⟩ : {H // H.computer.Defined}) =
    ⟨total K, Computer.total_defined K.computer⟩ := Subtype.ext h
  simpa using congrArg (fun x => x.val.recover x.property) e

def projection (H : Machine.{u}) (h : H.computer.Defined) : H ⟶ total (H.recover h) :=
  ⟨H.computer.projection h, id, fun _ => rfl, fun a s =>
    congrArg (Option.map (H.read a)) (H.computer.eval_spec h (H.op a) s).symm⟩

noncomputable def recoverIso (H : Machine.{u}) (h : H.computer.Defined)
    (inj : Function.Injective H.computer.step) : H ≅ total (H.recover h) :=
  let i := H.computer.recoverIso h inj
  { hom := H.projection h
    inv := ⟨i.inv, id, fun a => (H.computer.recoverEquiv h inj).symm_apply_apply (H.op a),
      fun a s => ((H.projection h).map_reply a s).symm⟩
    hom_inv_id := Hom.ext i.hom_inv_id rfl
    inv_hom_id := Hom.ext i.inv_hom_id rfl }

end Machine
end Silmaril.Semantics.MaurerUB
