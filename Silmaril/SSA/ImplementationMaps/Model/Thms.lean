module

public import Silmaril.SSA.ImplementationMaps.Model.Defs

import Silmaril.Proofs.SSA.ImplementationMaps.Model

/-! The framed triple and the support bound give Krishnaswami's (I2) together. -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)

theorem reduct_equivariant (he : I.mach.Equivariant) : (reduct F keep).mach.Equivariant :=
  Proofs.reduct_equivariant keep he

theorem reduct_noInvent (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W) :
    (reduct F keep).mach.NoInvent :=
  Proofs.reduct_noInvent keep hi hw

theorem fullCode_natural (F : Syntax I) : Natural (𝔸 := 𝔸) F.fullCode :=
  Proofs.fullCode_natural F

theorem reduct_op (a : I.sig.Act) :
    Preserves I.M (reduct F keep).M (Tree.op a) (F.fullCode a) :=
  Proofs.reduct_op keep a

theorem reduct_out (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
    {X : Type} [Nominal 𝔸 X] {e : I.T X} {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) e)
    {w : W} (safe : ¬ (reduct F keep).M.Faults e w) :
    (reduct F keep).M.out e w = I.M.out (expand F.fullCode e) w :=
  Proofs.reduct_out keep he hi hw hs safe

theorem contract_valid {E D : EffAlg I} {G : Effects F E D} {U V : Specs I}
    (H : Actions G U V) (K : Logic F) (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hw : NomSepAlg.W1 𝔸 W) (hw' : NomSepAlg.W2 𝔸 W) (hs : ∀ f, (V.sp f).Valid (V.fresh f))
    (ha : ∀ {Δ k} (L : LTyR I Δ k) (r s : RTm I Δ k .reg) (P : Assn I Δ),
      V.ax L r s P → EqReg L r s P)
    (f : S.EOp) (nb : (F.body f).isSome →
      E.pred .nb (E.act f (Γ := [(U.sp f).G, S.esrc f]) (.var (.s .z)))) :
    (contract F keep (U.sp f)).Valid (U.fresh f) :=
  Proofs.contract_valid keep H K he hi hw hw' hs ha f nb

end SSA.Ref.ImplementationMaps
