module

public import Silmaril.SSA.PowersetComparison.Closure.Defs

import Silmaril.Proofs.SSA.PowersetComparison.Closure

/-! New invariance argument for Neel Krishnaswami's powerset control rules.
The two inductions use AssertionPowerset's region and equation soundness APIs. -/

public section

namespace Silmaril.SSA.PowersetComparison

open _root_.SSA SSA.SepAlg AssertionPowerset

variable {H X Y : Type} [SepAlg H] {S : Sig} {C : Spec H S} {U : Set H}

variable {L : S.LTy} {Q : Post H (C.Exit L)} {fr : Bool}

/-- A derivation remains sound if all the contracts are interpreted
up to an arbitrary spare part, including at recursive exits. -/
theorem typed_up (ok : ValidUp C) {Γ : Ctx S} {P : S.CTy} {t : LTm S Γ L P}
    {γ : C.Env Γ} {x : C.Arg P} (d : C.Der fr t γ x U Q) :
    Triple (up U) (C.run t γ x) (upPost Q) :=
  Proofs.typed_up ok d

/-- Without extensionality, every equation is invariant under this
weakening, provided the signature equations are still valid. -/
theorem equal_up (ok : ValidUp C) {G : C.Schemas} (m : C.Models G) {p q : C.Point L}
    (d : C.EqDer G false fr p q U Q) : Equal (up U) p.eval.1 q.eval.1 (upPost Q) :=
  Proofs.equal_up ok m d

end Silmaril.SSA.PowersetComparison
