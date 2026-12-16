module

public import Silmaril.SSA.SignatureTransport.Logic.Defs
public import Silmaril.Proofs.SSA.SignatureTransport.Labels

/-!
# Target operation rules under the result-type cast

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

namespace Proofs

open SSA.Ref (CRuleD16)
open Specified.Ref (OpSpecs)
open Lockset.Ref (CDerOn)
open AnnotatedTransport (Call Fits GradeFits)

variable {p V} {G : OpSpecs (p.thread V)} {K : OpSpecs V} {E : CEffAlg (p.thread V)} {H : CEffAlg V}
  {Ax : CAx (p.thread V)} {Ay : CAx V} {R : Bool → CRuleD16 → Prop}
  (m : LogicMap p V G K E H Ax Ay R)

private theorem cast_lg {Ξ : Ctx U} {ζ : Comp Ξ} {Z Z' : U.Ty} (e : Z = Z')
    (v : Tm U .pure ζ.ctx Z) : Tm.castTy e v.lg = (Tm.castTy e v).lg := by cases e; rfl

variable {ξ : Comp Γ} {f : S.EOp} {v : Tm S .pure ξ.ctx (S.esrc f)}
  {L : LTyR (p.thread V).parts Γ l} {r s : CTm (p.thread V) (S.etrg f :: Γ) ξ.c l .reg}
  {μ : Mode} {fresh b : Bool}

theorem arg_lg : argument h f v.lg = (Tm.castTy (h.esrc f).symm (value h ξ v)).lg := by
  unfold argument
  rw [value_lg, cast_lg]

private theorem cast_reg {Ξ : Ctx U} {ζ : Comp Ξ} {k : U.LTy} {M : LTyR V.parts Ξ k}
    {Z Z' : U.Ty} (e : Z = Z') {w : CTm V (Z :: Ξ) ζ.c k .reg} {P : CAssn V (Z :: Ξ)} {δ : H.E Ξ}
    (d : CDerOn K H Ay R (.reg μ M.wk w P (H.wk δ))) :
    CDerOn K H Ay R (.reg μ M.wk (castBody e w) (castPost e P) (H.wk δ)) := by cases e; exact d

private theorem cast_eq {Ξ : Ctx U} {ζ : Comp Ξ} {k : U.LTy} {M : LTyR V.parts Ξ k}
    {Z Z' : U.Ty} (e : Z = Z') {u w : CTm V (Z :: Ξ) ζ.c k .reg} {P : CAssn V (Z :: Ξ)}
    (d : CDerOn K H Ay R (.eqReg b M.wk u w P)) :
    CDerOn K H Ay R (.eqReg b M.wk (castBody e u) (castBody e w) (castPost e P)) := by
  cases e; exact d

theorem call_reg {ε : E.E Γ} (hc : R false (if fresh then .opFresh else .op))
    (a : Call G f v.lg fresh)
    (d : CDerOn K H Ay R ((p.annotations V).image m.grade (.reg μ L.wk r a.post (E.wk ε)))) :
    CDerOn K H Ay R ((p.annotations V).image m.grade
      (.reg μ L (.op f v r) a.pre (E.seq (E.act f v.lg) ε))) := by
  have ha := m.typing hc a
  have he := m.effect hc a ε
  rw [arg_lg] at ha he
  simp only [Annotations.image, label_wk p V, m.toGrades.wk] at d
  exact Fits.reg hc ha he (cast_reg (h.etrg f).symm d)

theorem call_eq (hc : R b (if fresh then .congOpFresh else .congOp))
    (a : Call G f v.lg fresh)
    (d : CDerOn K H Ay R ((p.annotations V).image m.grade (.eqReg b L.wk r s a.post))) :
    CDerOn K H Ay R ((p.annotations V).image m.grade (.eqReg b L (.op f v r) (.op f v s) a.pre)) := by
  have ha := m.equation hc a
  rw [arg_lg] at ha
  simp only [Annotations.image, label_wk p V] at d
  exact Fits.eqReg hc ha (cast_eq (h.etrg f).symm d)

end Proofs

end SSA.SignatureTransport
