module

import Silmaril.SSA.RunCong.EqSemRunsRules.Thms
import Silmaril.SSA.RunCong.Interface.EqPoolRuns.Thms

/-! Clients of Neel Krishnaswami's rules for abstract SC run equality. -/

namespace SSA.Designated.SC
open SSA.Designated.Ref
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} {Γ : Ctx S} {ξ : Comp Γ} {l k j : S.LTy}
  {E : EqSemRuns T} {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
  {M : LTyR T.parts Γ j}

-- Abstract a region into a label, then jump with a pure argument.
example {U : S.Ty} {P : CAssn T (U :: Γ)} {r r' : CTm T (U :: Γ) ξ.c l .reg}
    (φ : Fx) (v : Tm S .pure ξ.ctx U) (h : E.Reg L.wk r r' P) :
    E.Reg L (.app (.lam r) v) (.app (.lam r') v) (P.subst v.lg) :=
  SSA.SC.CEqRegRuns.app (CEqLabRuns.lam φ h) v

-- Change the exit label and the feedback body together. Extract
-- partial validity of the new loop without a termination premise.
example {s s' : CTm T Γ ξ l (.lab k)} {t t' : CTm T Γ ξ (.prod k j) (.lab j)}
    (exit : E.Lab L s s' K) (body : E.Lab (.prod K M) t t' M) :
    (scRuns T).ValidLab L (.fix s' t') M :=
  (CEqLabRuns.fix exit body).right

-- Under W1 both the incoming and the outgoing assertions carry the frame.
example {P : CAssn T Γ} {r r' : CTm T Γ ξ l .reg} (w : NomSepAlg.W1 A W)
    (eq : CEqRegRuns E L r r' P) (f : CAssn T Γ) :
    E.Reg (L.star f) r r' (P.star f) :=
  CEqRegRuns.frame w eq f

-- Specializing the abstract judgments to the earlier pool constructor
-- reduces to the concrete region and label predicates.
variable {he : I.mach.Equivariant} {hi : I.mach.NoInvent} {hw : NomSepAlg.W1 A W}
  {hl : ∀ a, I.mach.LocalAct a} {inf : PoolDaggerInf T}

example {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} :
    CEqRegRuns (EqSemRuns.ofPool T he hi hw hl inf) L r r' P ↔ PoolRelRuns.Reg L r r' P :=
  Iff.rfl

example {t t' : CTm T Γ ξ l (.lab k)} :
    CEqLabRuns (EqSemRuns.ofPool T he hi hw hl inf) L t t' K ↔ PoolRelRuns.Lab L t t' K :=
  Iff.rfl

end SSA.Designated.SC
