module

public import Silmaril.SSA.PowersetComparison.Transport.Defs

import Silmaril.Proofs.SSA.PowersetComparison.Transport

/-! New change-of-model proofs for Neel Krishnaswami's powerset calculus.
The pure-value induction follows AssertionPowerset.Erasure. -/

public section

namespace Silmaril.SSA.PowersetComparison

open _root_.SSA AssertionPowerset

variable {S : Sig} {H : Type} [SepAlg H] {C : Spec H S} (a : Actions C)
  {Γ Δ : Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}
  {U : Set H} {Q : Post H (C.Exit L)} {fr : Bool} {p q : C.Point L}

theorem value {Γ : SSA.Ctx S} {A : S.Ty} (v : SSA.Tm S .pure Γ A) (γ : C.Env Γ) :
    C.interp.interpP v γ = (replace C a).interp.interpP v (env a γ) :=
  Proofs.value a v γ

theorem step (h : Spec.Step p q) : Spec.Step (point a p) (point a q) :=
  Proofs.step a h

/-- Typings see the contracts, never the implementations. -/
theorem derive {t : LTm S Γ L P} {γ : C.Env Γ} {x : C.Arg P} (h : C.Der fr t γ x U Q) :
    (replace C a).Der fr t (env a γ) x U Q :=
  Proofs.derive a h

/-- Without extensionality, derivations including simulation use only the
pure part, contracts and signature equations. -/
theorem change_model {G : C.Schemas} (h : C.EqDer G false fr p q U Q) :
    (replace C a).EqDer (transport a G) false fr (point a p) (point a q) U Q :=
  Proofs.change_model a h

end Silmaril.SSA.PowersetComparison
