module

public import Silmaril.SSA.AnnotatedTransport.Calls.Thms

/-!
# Changing the annotated logic of a thread model

New Silmaril results for Neel Krishnaswami's `ssa-v2`, concurrent model
§5.14 and theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.AnnotatedTransport

open Designated.Ref
open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)
open Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}

/-- Grade operations used by derivations. No iteration or substitution law
beyond weakening is needed. The action grade is compared at actual calls. -/
structure Grades (E H : CEffAlg T) where
  grade : ∀ {Γ : Ctx S}, E.E Γ → H.E Γ
  wk : ∀ {Γ : Ctx S} {X : S.Ty} (ε : E.E Γ), grade (E.wk (A := X) ε) = H.wk (grade ε)
  le : ∀ {Γ : Ctx S} {P : CAssn T Γ} {ε δ : E.E Γ}, E.le P ε δ → H.le P (grade ε) (grade δ)
  pred : ∀ {Γ : Ctx S} {π : Pred} {ε : E.E Γ}, E.pred π ε → H.pred π (grade ε)
  one : ∀ {Γ : Ctx S}, grade (E.one (Γ := Γ)) = H.one
  observe : ∀ {Γ : Ctx S}, grade (E.observe (Γ := Γ)) = H.observe
  fork : ∀ {Γ : Ctx S}, grade (E.fork (Γ := Γ)) = H.fork
  newlock : ∀ {Γ : Ctx S}, grade (E.newlock (Γ := Γ)) = H.newlock
  seq : ∀ {Γ : Ctx S} (ε δ : E.E Γ), grade (E.seq ε δ) = H.seq (grade ε) (grade δ)
  join : ∀ {Γ : Ctx S} (ε δ : E.E Γ), grade (E.join ε δ) = H.join (grade ε) (grade δ)
  par : ∀ {Γ : Ctx S} (ε δ : E.E Γ), grade (E.par ε δ) = H.par (grade ε) (grade δ)
  joinT : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.tid)), grade (E.joinT v) = H.joinT v
  detach : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.tid)), grade (E.detach v) = H.detach v
  acquire : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.lck)), grade (E.acquire v) = H.acquire v
  acquire1 : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.lck)), grade (E.acquire1 v) = H.acquire1 v
  release : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.lck)), grade (E.release v) = H.release v
  destroy : ∀ {Γ : Ctx S} (v : Tm S .pure Γ (.base T.lck)), grade (E.destroy v) = H.destroy v

variable {E H : CEffAlg T} {G K : OpSpecs T} {Ax Ay : CAx T}
  {R : Bool → CRuleD16 → Prop}

/-- Keep the terms and stoup types. Only a region typing has a grade to map. -/
def Grades.map (u : Grades E H) : CJudg T E → CJudg T H
  | .reg μ L r P ε => .reg μ L r P (u.grade ε)
  | .lab μ L t M => .lab μ L t M
  | .eqReg b L r s P => .eqReg b L r s P
  | .eqLab b L t s M => .eqLab b L t s M

/-- Rules that write or compare the predicate summary of a grade. -/
def ReadsFx (R : Bool → CRuleD16 → Prop) : Prop :=
  R false .lam ∨ R false .app ∨ R false .thenReg ∨ R false .thenLab ∨ R false .roInv

/-- A morphism of annotated specifications, grades and region axioms over
one interpretation. Requirements on contracts depend on the enabled rules. -/
structure LogicMap (G K : OpSpecs T) (E H : CEffAlg T) (Ax Ay : CAx T)
    (R : Bool → CRuleD16 → Prop) extends Grades E H where
  fx : ReadsFx R → ∀ {Γ : Ctx S} (ε : E.E Γ), H.fx (grade ε) = E.fx ε
  axioms : ∀ {b : Bool}, R b .law → ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {r s : CTm T Γ ξ l .reg} {P : CAssn T Γ}, Ax L r s P → Ay L r s P
  typing : ∀ {fresh : Bool}, R false (if fresh then .opFresh else .op) →
    ∀ {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} (a : Call G f v fresh),
      Fits K f v fresh (R false .conseq) a.pre a.post
  effect : ∀ {fresh : Bool}, R false (if fresh then .opFresh else .op) →
    ∀ {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
      (a : Call G f v fresh) (ε : E.E Γ),
      GradeFits H (R false .subEffectReg) a.pre (H.seq (H.act f v) (grade ε))
        (grade (E.seq (E.act f v) ε))
  equation : ∀ {b fresh : Bool}, R b (if fresh then .congOpFresh else .congOp) →
    ∀ {Γ : Ctx S} {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)} (a : Call G f v fresh),
      Fits K f v fresh (R b .eqConseq) a.pre a.post

end SSA.AnnotatedTransport
