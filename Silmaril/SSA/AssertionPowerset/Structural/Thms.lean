module

public import Silmaril.SSA.AssertionPowerset.Equations.Thms
import Silmaril.Proofs.SSA.AssertionPowerset.Structural.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Spec

open _root_.SSA SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L E M N : S.LTy} {P : S.CTy} {p q : C.Point L} {γ : C.Env Γ}
    {U : Set H} {Q : Post H (C.Exit L)} {ext fr : Bool}

theorem eq_frame_free (e : C.EqDer G ext false p q U Q) (F : Set H) :
    C.EqDer G ext false p q (star U F) (fun x => star (Q x) F) :=
  Proofs.eq_frame_free e F

theorem eq_remove_frame (d : C.EqDer G ext fr p q U Q) : C.EqDer G ext false p q U Q :=
  Proofs.eq_remove_frame d

theorem eq_union {A : Type*} (F : A → Set H) :
    C.EqDer G ext fr p q (⋃ a, F a) Q ↔ ∀ a, C.EqDer G ext fr p q (F a) Q :=
  Proofs.eq_union F

end Silmaril.SSA.AssertionPowerset.Spec
