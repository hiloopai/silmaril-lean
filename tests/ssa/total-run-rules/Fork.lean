module

import Silmaril.SSA.TotalRunRules.Thms

/-!
Neel Krishnaswami's two fields of PoolForkLawsRuns at the original pre-
and postconditions. Change the moved code's total premise to validity on
runs and no DivAt. Read the original conclusion out of the stronger typed one.
-/

namespace SSA.TotalRunRules.Example

open Designated Designated.Ref Designated.SC Nom SepAlg
open RunEffects.Judgment (NoAutonomousDivergence)
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {U : S.Ty}
  {F Φ : CAssn T Γ} (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)

include he hi hw hl h0

example (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg} {φ : Fx}
    (d : CTm T Γ ξ (.arr U) .reg) (r : CTm T (U :: Γ) ξ.c l .reg)
    (hc : c.Local) (pure : Φ.IsPure) (ent : F.Entails Φ)
    (vc : (scRuns T).ValidReg (.arr .unit ((Designated.Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ)
      c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (nd : NoAutonomousDivergence c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (v : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) F)
    (v' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) F) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) F :=
  fun γ q hq D g k => (forkFirst he hi hw hl h0 P Q d r hc pure ent vc (regQuiet nd) v v' γ q hq D g k).2.2

example (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg)
    {d : CTm T Γ ξ (.arr U) .reg} {Ld : LTyR T.parts Γ (.arr U)}
    (r : CTm T (U :: .base T.tid :: Γ) ξ.c.c l .reg) (hd : d.Local)
    (vd : (scRuns T).ValidReg Ld d F) (nd : NoAutonomousDivergence d F)
    (v : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (v' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolEqAtRuns (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  fun γ q hq D g k => (forkPast he hi hw hl h0 P Q c r hd vd (regQuiet nd) v v' γ q hq D g k).2.2

end SSA.TotalRunRules.Example
