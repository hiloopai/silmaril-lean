module

import Silmaril.SSA.RunCong.Interface.Thms

/-! Public clients of Neel Krishnaswami's SC run equality (§4.15).
None of the inputs below is a threadwise safety proof. -/

namespace SSA.Designated.SC.RunCong.Client
open Nom SepAlg SSA.Designated.Ref
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} {X : Type} [Nominal A X]
  {Q : Post T X} {Sp : Stop T} {D : Finset A} {p : Part A W T.Fml}
  {c d : T.Tr X}

-- An immediate return satisfies the actual post for every larger reservation.
example (x : X) (hx : Supports (↑D : Set A) (Tree.ret x : T.Tr X))
    (hQ : Monotone Q) (member : (x, p) ∈ Q D) :
    PoolRelRuns T Q Sp D (Tree.ret x) (Tree.ret x) p :=
  PoolRelRuns.refl (Pool.ValidRuns.ret hx (fun _ h => hQ h member))

-- Extract a framed run triple for the other tree through the abstract API.
example (E : EqSemRuns T) {f pf : Part A W T.Fml} (h : E.Rel Q (fun _ => ∅) D c d p)
    (hQ : Monotone Q) (hp : supp pf ⊆ D) (j : Join p f pf) :
    Pool.ValidRuns I.Mt T.sem (Machine.framePostD Q f) (fun _ => ∅) D d pf :=
  E.valid' (E.frame hQ hp h j)

-- The imported instance uses the identical relation, including joint deadlock.
example (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
    (hl : ∀ a, I.mach.LocalAct a) (hinf : SSA.SC.PoolDaggerInf T) :
    (SSA.SC.EqSemRuns.ofPool T he hi hw hl hinf).Rel Q Sp D c d p ↔
      PoolRelRuns T Q Sp D c d p := Iff.rfl

-- The historical relation and source rule also compose via dot notation.
example (q : Monotone Q) (sp : Monotone Sp) (eq : PoolRelR T Q Sp D c d p) :
    Pool.ValidRuns I.Mt T.sem Q Sp D d p :=
  (eq.poolRelRuns q sp).symm.safe

-- The compatibility constructor reduces to the source constructor.
example (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
    (hl : ∀ a, I.mach.LocalAct a) (right : BindRight T) (iter : Iter T) :
    EqSemRuns.poolOfBindIter T he hi hw hl (right := right) iter =
      SSA.SC.EqSemRuns.ofPool T he hi hw hl iter.inf := rfl

-- Compatibility with the earlier constructor.
example (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent)
    (right : BindRight T) (iter : Iter T) (fr : Frame T)
    (h : (EqSemRuns.poolOf T hw hm he hi right iter fr).Rel Q Sp D c d p) :
    Pool.ShowsStuckS I.Mt T.sem Sp D d c p :=
  (PoolRelRuns.equiv h).2.stuck

end SSA.Designated.SC.RunCong.Client

namespace SSA.Designated.SC
open SSA.Designated.Ref
open scoped ProdAlg

-- Partial subsumption for a different output type uses W1 alone.
example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
    {T : ThrModel I.toInterpretation N} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L L' : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ : Fx}
    (hw : NomSepAlg.W1 A W) (eq : PoolRelRuns.Reg L r r' P)
    (upper : RunEffects.Reg .part L' r' P δ) : RunEffects.Reg .part L' r P δ :=
  (eq.partial_iff hw L' δ).mpr upper

-- Use the same label predicate from the source namespace in the reverse direction.
example {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
    {T : ThrModel I.toInterpretation N} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
    {L : LTyR T.parts Γ l} {t t' : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
    (eq : SSA.SC.PoolRelRuns.Lab L t t' K) : RunEffects.LabLe t' t K :=
  eq.symm.le

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  {T : ThrModel I.toInterpretation N} {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
  {t t' : CTm T Γ ξ l (.lab k)} {K : LTyR T.parts Γ k}
  {he : I.mach.Equivariant} {hi : I.mach.NoInvent} {hw : NomSepAlg.W1 A W}
  {hl : ∀ a, I.mach.LocalAct a} {hinf : SSA.Ref.PoolDaggerInf T}

example (E : EqSemRuns T) (h : E.Reg L r r' P) : (scRuns T).ValidReg L r' P :=
  (h.symm.trans h).valid

example (E : EqSemRuns T) (h : (scRuns T).ValidLab L t K) (w : NomSepAlg.W1 A W) :
    E.Lab L t t K :=
  (SSA.SC.EqSemRuns.Lab.refl_iff w).mpr h

-- Both interpretations reduce without a transport lemma or a safety conversion.
example : (EqSemRuns.ofPool T he hi hw hl hinf).Reg L r r' P ↔ PoolRelRuns.Reg L r r' P :=
  Iff.rfl

example : (EqSemRuns.ofPool T he hi hw hl hinf).Lab L t t' K ↔ PoolRelRuns.Lab L t t' K :=
  Iff.rfl

example (h : (EqSemRuns.ofPool T he hi hw hl hinf).Reg L r r' P) :
    RunEffects.RegLe r' r P :=
  PoolRelRuns.Reg.le h.symm

-- The new instance supplies both infinite observations with no loop premise.
example : (SSA.SC.EqSemRuns.pool T he hi hw hl).Reg L r r' P ↔ PoolRelRuns.Reg L r r' P :=
  Iff.rfl

example : (EqSemRuns.pool T he hi hw hl).Lab L t t' K ↔ PoolRelRuns.Lab L t t' K :=
  Iff.rfl

-- Projecting the two observations from the full order gives the same instance.
example : EqSemRuns.ofPool T he hi hw hl
    (RunCong.Iter.inf (RunCong.iter (T := T) hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw))) = EqSemRuns.pool T he hi hw hl := rfl

example {L' : LTyR T.parts Γ l} {δ : Fx}
    (h : (EqSemRuns.pool T he hi hw hl).Reg L r r' P) :
    RunEffects.Reg .part L' r P δ ↔ RunEffects.Reg .part L' r' P δ :=
  PoolRelRuns.Reg.partial_iff h hw L' δ

-- Total subsumption retains a separate triple for the lower endpoint.
-- Its requested exit stoup need not be the stoup of the equation.
example {L' : LTyR T.parts Γ l} {δ : Fx}
    (h : (EqSemRuns.pool T he hi hw hl).Reg L r r' P) (lower : (scTot T).ValidReg L' r P)
    (upper : RunEffects.EffReg L' r' P δ) : RunEffects.Reg .tot L' r P δ :=
  RunEffects.Reg.subTotal hw (PoolRelRuns.Reg.le h) lower upper

example {L' : LTyR T.parts Γ l}
    (h : (EqSemRuns.pool T he hi hw hl).Lab L t t' K) (lower : (scTot T).ValidLab L' t K)
    (upper : RunEffects.EffLab L' t' K) : RunEffects.Lab .tot L' t K :=
  RunEffects.Lab.subTotal hw (PoolRelRuns.Lab.le h) lower upper

end SSA.Designated.SC
