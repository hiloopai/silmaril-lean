module

public import Silmaril.SSA.Krishnaswami.Conc.Eq.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaComm.Thms
import Silmaril.Proofs.SSA.ContextsComparison.UpTo.Rules

/-! # Derived stoup and havoc rules of Neel Krishnaswami’s concurrent calculus -/

public section

namespace SSA.ContextsComparison.UpTo

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {l k m : S.LTy} {L : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
  {N : LTyR T.parts Γ m} {P : CAssn T Γ} {b : Bool}

section Havoc

variable (cl : CLaw.SubstClosed 𝓔 Ax) {r r' : CTm T Γ l .reg} {Q Q' : Assn I Γ}
  (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) {ε : 𝓔.E Γ}
include cl hd

/-- Havoc of a precise subpart preserves the partial input contract. -/
theorem typing (h : CDer Sg 𝓔 Ax (.reg .part L r ((liftA T Q).star P) ε)) :
    CDer Sg 𝓔 Ax (.reg .part L (CTm.havoc Q r) ((liftA T Q).star P)
      (𝓔.seq 𝓔.exhale (𝓔.seq 𝓔.inhale ε))) :=
  Proofs.typing cl hd h

/-- A continuation equation need only hold on the restored part and the frame. -/
theorem congruence (e : CDer Sg 𝓔 Ax (.eqReg b L r r' ((liftA T Q).star P))) :
    CDer Sg 𝓔 Ax (.eqReg b L (CTm.havoc Q r) (CTm.havoc Q r') ((liftA T Q).star P)) :=
  Proofs.congruence cl hd e

/-- Idempotence at an arbitrary body, hence also under label abstraction. -/
theorem idem (h : CDer Sg 𝓔 Ax (.reg .part L r ((liftA T Q).star P) ε)) :
    CDer Sg 𝓔 Ax (.eqReg b L (CTm.havoc Q (CTm.havoc Q r)) (CTm.havoc Q r)
      ((liftA T Q).star P)) :=
  Proofs.idem cl hd h

/-- Strengthening the ignored assertion is sound even with thread nodes in the body. -/
theorem ignores_weaken (ent : Q'.Entails Q)
    (h : CDer Sg 𝓔 Ax (.reg .part L r ((liftA T Q).star P) ε))
    (ig : CDer Sg 𝓔 Ax (.eqReg b L r (CTm.havoc Q r) ((liftA T Q).star P))) :
    CDer Sg 𝓔 Ax (.eqReg b L r (CTm.havoc Q' r) ((liftA T Q').star P)) :=
  Proofs.ignores_weaken cl hd ent h ig

end Havoc

section Stoup

variable {η : CTm T Γ k (.lab k)} {t : CTm T Γ l (.lab k)}
  {r r' : CTm T Γ k .reg} {v v' : CTm T Γ k (.lab m)} {ε δ φ ψ : 𝓔.E Γ}

/-- S4 is unnecessary if both substituted endpoints have partial typings. -/
theorem intro_reg (ht : CDer Sg 𝓔 Ax (.lab .part L t M))
    (hr : CDer Sg 𝓔 Ax (.reg .part M r P ε)) (hs : CDer Sg 𝓔 Ax (.reg .part M r' P δ))
    (hr' : CDer Sg 𝓔 Ax (.reg .part L (r.ssubst t) P φ))
    (hs' : CDer Sg 𝓔 Ax (.reg .part L (r'.ssubst t) P ψ))
    (eq : CDer Sg 𝓔 Ax (.eqReg b M r r' P)) :
    CDer Sg 𝓔 Ax (.eqReg b L (r.ssubst t) (r'.ssubst t) P) :=
  Proofs.intro_reg ht hr hs hr' hs' eq

/-- Up-to elimination for any exit transformation absorbed by the receiving labels. -/
theorem use_reg (ht : CDer Sg 𝓔 Ax (.lab .part L t M)) (hη : CDer Sg 𝓔 Ax (.lab .part M η M))
    (hc : CDer Sg 𝓔 Ax (.lab .part L (η.ssubst t) M))
    (hr : CDer Sg 𝓔 Ax (.reg .part M r P ε)) (hs : CDer Sg 𝓔 Ax (.reg .part M r' P δ))
    (hr' : CDer Sg 𝓔 Ax (.reg .part M (r.ssubst η) P φ))
    (hs' : CDer Sg 𝓔 Ax (.reg .part M (r'.ssubst η) P ψ))
    (ig : CDer Sg 𝓔 Ax (.eqLab b L t (η.ssubst t) M))
    (eq : CDer Sg 𝓔 Ax (.eqReg b M (r.ssubst η) (r'.ssubst η) P)) :
    CDer Sg 𝓔 Ax (.eqReg b L (.slet t r) (.slet t r') P) :=
  Proofs.use_reg ht hη hc hr hs hr' hs' ig eq

/-- For labels too, S4 is unnecessary if both substituted endpoints have partial typings. -/
theorem intro_lab (ht : CDer Sg 𝓔 Ax (.lab .part L t M))
    (hr : CDer Sg 𝓔 Ax (.lab .part M v N)) (hs : CDer Sg 𝓔 Ax (.lab .part M v' N))
    (hr' : CDer Sg 𝓔 Ax (.lab .part L (v.ssubst t) N))
    (hs' : CDer Sg 𝓔 Ax (.lab .part L (v'.ssubst t) N))
    (eq : CDer Sg 𝓔 Ax (.eqLab b M v v' N)) :
    CDer Sg 𝓔 Ax (.eqLab b L (v.ssubst t) (v'.ssubst t) N) :=
  Proofs.intro_lab ht hr hs hr' hs' eq

/-- Label up-to elimination for any exit transformation absorbed by the receiving labels. -/
theorem use_lab (ht : CDer Sg 𝓔 Ax (.lab .part L t M)) (hη : CDer Sg 𝓔 Ax (.lab .part M η M))
    (hc : CDer Sg 𝓔 Ax (.lab .part L (η.ssubst t) M))
    (hr : CDer Sg 𝓔 Ax (.lab .part M v N)) (hs : CDer Sg 𝓔 Ax (.lab .part M v' N))
    (hr' : CDer Sg 𝓔 Ax (.lab .part M (v.ssubst η) N))
    (hs' : CDer Sg 𝓔 Ax (.lab .part M (v'.ssubst η) N))
    (ig : CDer Sg 𝓔 Ax (.eqLab b L t (η.ssubst t) M))
    (eq : CDer Sg 𝓔 Ax (.eqLab b M (v.ssubst η) (v'.ssubst η) N)) :
    CDer Sg 𝓔 Ax (.eqLab b L (.slet t v) (.slet t v') N) :=
  Proofs.use_lab ht hη hc hr hs hr' hs' ig eq

end Stoup

end SSA.ContextsComparison.UpTo
