module

public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.RunCong.Interface.Thms
import Silmaril.Proofs.SSA.RunForkOrder.Regions

/-!
# Local fork laws from the total safety of the moved region

Independent proofs using Neel Krishnaswami's `SC/Thread/PoolLawGoals.lean`
and Silmaril's SC tree laws on valid runs. See
`docs/ssa/ssa-v2/comparisons/run-fork-order.md`.
-/

public section

namespace SSA.RunForkOrder

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {U : S.Ty} {F Φ : CAssn T Γ}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)

include he hi hw hl h0

/-- A local child can run first. Its total contract may have any exit
post. Both complete programs must be partially valid at the common type. -/
theorem forkFirst (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg}
    {Lc : LTyR T.parts Γ (.arr .unit)} (d : CTm T Γ ξ (.arr U) .reg)
    (r : CTm T (U :: Γ) ξ.c l .reg) (hc : c.Local) (hp : Φ.IsPure) (hf : F.Entails Φ)
    (ht : CValidRegT Lc c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (v : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) F)
    (v' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) F) :
    PoolRelRuns.Reg L (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) F :=
  Proofs.forkFirst he hi hw hl h0 P Q d r hc hp hf ht v v'

/-- A fork commutes with a local, total parent prefix. At a fitting
start the fork precondition is precise, so every split gives the
parent the part satisfying the frame assertion. -/
theorem forkPast (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg)
    {d : CTm T Γ ξ (.arr U) .reg} {Ld : LTyR T.parts Γ (.arr U)}
    (r : CTm T (U :: .base T.tid :: Γ) ξ.c.c l .reg) (hd : d.Local) (ht : CValidRegT Ld d F)
    (v : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (v' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolRelRuns.Reg L (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  Proofs.forkPast he hi hw hl h0 P Q c r hd ht v v'

end SSA.RunForkOrder
