module

public import Silmaril.SSA.TotalRunRules.Regions.Thms
public import Silmaril.SSA.TotalRunRules.Local.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsFork.Thms
import Silmaril.Proofs.SSA.TotalRunRules.Fork

/-!
The two scheduling equations in Neel Krishnaswami's total-runs.md §3.1, §6 (P3).
The conclusion includes validity at the original typed post on both sides.
-/

public section

namespace SSA.TotalRunRules

open Nom SepAlg Pool
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
/-- Put the other part in the quiet observer. The reservation in HasStart
may grow to name that observer. -/
theorem start_of_join {sem : F → Set (Part A W F)} {D : Finset A} {p f pf : Part A W F}
    (st : HasStart S X sem D pf) (j : Join p f pf) : HasStart S X sem D p :=
  Proofs.start_of_join st j

end SSA.TotalRunRules

namespace SSA.TotalRunRules

open Designated Designated.Ref Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {P : CAssn T Γ} {r d : CTm T Γ ξ l .reg}
  {U : S.Ty} {F Φ : CAssn T Γ}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)

include he hw hl h0 in
/-- At a valid local region the quiet and all-observer tests coincide. -/
theorem localReg_iff (loc : r.Local) (v : (scRuns T).ValidReg L r P) :
    RunEffects.Judgment.NoAutonomousDivergence r P ↔ RegQuiet r P :=
  ⟨regQuiet, fun nd => noDivAt_iff.2 fun γ q hq D hg hp =>
    (local_noDivAt_iff hw (Model.mt_not_blocked h0) (Model.mt_equivariant he) T.sem_smul
      (CTm.den_local_reg hl hw r loc γ) hp (v γ q hq D hg hp)).2 (nd γ q hq D hg hp)⟩

include he hi hw hl h0

/-- Serialize a local child. Its own partial contract can have any post.
Keep the original pure assertion and entailment at the child entry. -/
theorem forkFirst (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg}
    {Lc : LTyR T.parts Γ (.arr .unit)} (d : CTm T Γ ξ (.arr U) .reg)
    (r : CTm T (U :: Γ) ξ.c l .reg) (hc : c.Local) (hp : Φ.IsPure) (hf : F.Entails Φ)
    (vc : (scRuns T).ValidReg Lc c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (nd : RegQuiet c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (v : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) F)
    (v' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) F) :
    PoolRelRuns.Reg L (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) F :=
  Proofs.forkFirst he hi hw hl h0 P Q d r hc hp hf vc nd v v'

/-- Move the fork past a local parent prefix at any partial post. Fork
validity supplies precision wherever the combined part has a start. -/
theorem forkPast (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg)
    {d : CTm T Γ ξ (.arr U) .reg} {Ld : LTyR T.parts Γ (.arr U)}
    (r : CTm T (U :: .base T.tid :: Γ) ξ.c.c l .reg) (hd : d.Local)
    (vd : (scRuns T).ValidReg Ld d F) (nd : RegQuiet d F)
    (v : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (v' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolRelRuns.Reg L (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) :=
  Proofs.forkPast he hi hw hl h0 P Q c r hd vd nd v v'

end SSA.TotalRunRules
