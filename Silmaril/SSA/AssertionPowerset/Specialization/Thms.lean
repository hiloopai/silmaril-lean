module

public import Silmaril.SSA.AssertionPowerset.Specialization.Defs
import Silmaril.Proofs.SSA.AssertionPowerset.Specialization.Laws

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Spec

open _root_.SSA
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S}
    {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {t s : LTm S Γ L P} {p q : C.Point L}

theorem plain_lab (a : Plain t s) : LEqv t s :=
  Proofs.plain_lab a

theorem step_eval (h : Step p q) : p.eval = q.eval :=
  Proofs.step_eval h

theorem step_der (h : Step p q) (U : Set H) (Q : Post H (C.Exit L)) :
    p.der U Q ↔ q.der U Q :=
  Proofs.step_der h U Q

end Silmaril.SSA.AssertionPowerset.Spec
