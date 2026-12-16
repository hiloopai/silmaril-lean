module

public import Silmaril.SSA.SignatureTransport.Structural.Thms

/-!
# Logic signature morphisms

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open AnnotatedTransport (Fits GradeFits Call ReadsFx)

/-- The argument at the target action, including its source-type cast. -/
noncomputable def argument (h : S.Hom U) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)) :
    Tm U .pure (h.ctx Γ) (U.esrc (h.eop f)) :=
  Tm.castTy (h.esrc f).symm (v.map h)

/-- The translated continuation assertion, with the target result binder. -/
def Restriction.post (f : S.EOp) (Q : CAssn (p.thread V) (S.etrg f :: Γ)) :
    CAssn V (U.etrg (h.eop f) :: h.ctx Γ) :=
  castPost (h.etrg f).symm ((p.annotations V).assn Q)

/-- Grade operations used by derivations. No iteration or substitution law
beyond weakening is needed. The action grade is compared at actual calls. -/
structure Grades (E : CEffAlg (p.thread V)) (H : CEffAlg V) where
  grade : ∀ {Γ : Ctx S}, E.E Γ → H.E (h.ctx Γ)
  wk : ∀ {Γ : Ctx S} {X : S.Ty} (ε : E.E Γ), grade (E.wk (A := X) ε) = H.wk (A := h.ty X) (grade ε)
  le : ∀ {Γ : Ctx S} {P : CAssn (p.thread V) Γ} {ε δ : E.E Γ},
    E.le P ε δ → H.le ((p.annotations V).assn P) (grade ε) (grade δ)
  pred : ∀ {Γ : Ctx S} {π : Pred} {ε : E.E Γ}, E.pred π ε → H.pred π (grade ε)
  one : ∀ {Γ : Ctx S}, grade (E.one (Γ := Γ)) = H.one
  observe : ∀ {Γ : Ctx S}, grade (E.observe (Γ := Γ)) = H.observe
  fork : ∀ {Γ : Ctx S}, grade (E.fork (Γ := Γ)) = H.fork
  newlock : ∀ {Γ : Ctx S}, grade (E.newlock (Γ := Γ)) = H.newlock
  seq : ∀ {Γ : Ctx S} (ε δ : E.E Γ), grade (E.seq ε δ) = H.seq (grade ε) (grade δ)
  join : ∀ {Γ : Ctx S} (ε δ : E.E Γ), grade (E.join ε δ) = H.join (grade ε) (grade δ)
  par : ∀ {Γ : Ctx S} (ε δ : E.E Γ), grade (E.par ε δ) = H.par (grade ε) (grade δ)
  joinT : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base N.tid)), grade (E.joinT v) = H.joinT (v.map h)
  detach : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base N.tid)), grade (E.detach v) = H.detach (v.map h)
  acquire : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base N.lck)), grade (E.acquire v) = H.acquire (v.map h)
  acquire1 : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base N.lck)), grade (E.acquire1 v) = H.acquire1 (v.map h)
  release : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base N.lck)), grade (E.release v) = H.release (v.map h)
  destroy : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base N.lck)), grade (E.destroy v) = H.destroy (v.map h)

/-- Logic morphism over an erased signature map. No field quantifies over
derivations. All tests of a changed call refer to enabled rules. -/
structure LogicMap (G : OpSpecs (p.thread V)) (K : OpSpecs V)
    (E : CEffAlg (p.thread V)) (H : CEffAlg V) (Ax : CAx (p.thread V)) (Ay : CAx V)
    (R : Bool → CRuleD16 → Prop) extends Grades p V E H where
  fx : ReadsFx R → ∀ {Γ : Ctx S} (ε : E.E Γ), H.fx (grade ε) = E.fx ε
  axioms : ∀ {b : Bool}, R b .law → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR (p.thread V).parts Γ l} {r s : CTm (p.thread V) Γ ξ l .reg}
    {P : CAssn (p.thread V) Γ}, Ax L r s P →
      Ay ((p.annotations V).label L) ((p.annotations V).term r)
        ((p.annotations V).term s) ((p.annotations V).assn P)
  typing : ∀ {fresh : Bool}, R false (if fresh then .opFresh else .op) →
    ∀ {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} (a : Call G f v fresh),
      Fits K (h.eop f) (argument h f v) fresh (R false .conseq)
        ((p.annotations V).assn a.pre) (p.post V f a.post)
  effect : ∀ {fresh : Bool}, R false (if fresh then .opFresh else .op) →
    ∀ {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
      (a : Call G f v fresh) (ε : E.E Γ),
      GradeFits H (R false .subEffectReg) ((p.annotations V).assn a.pre)
        (H.seq (H.act (h.eop f) (argument h f v)) (grade ε)) (grade (E.seq (E.act f v) ε))
  equation : ∀ {b fresh : Bool}, R b (if fresh then .congOpFresh else .congOp) →
    ∀ {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} (a : Call G f v fresh),
      Fits K (h.eop f) (argument h f v) fresh (R b .eqConseq)
        ((p.annotations V).assn a.pre) (p.post V f a.post)

end SSA.SignatureTransport
