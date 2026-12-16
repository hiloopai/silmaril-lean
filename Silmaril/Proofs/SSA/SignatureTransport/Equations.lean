module

public import Silmaril.Proofs.SSA.SignatureTransport.Stoup
public import Silmaril.Proofs.SSA.SignatureTransport.Substitution

/-!
# Value constructors and substitution instances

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

variable {ξ : Comp Γ} {q : S.CTy}

theorem term_subst₂ (t : CTm (p.thread V) (Y :: X :: Γ) ξ.c.c l q)
    (v : Tm S .pure ξ.ctx X) (w : Tm S .pure ξ.ctx Y) :
    (p.annotations V).term (t.subst₂ v w) =
      ((p.annotations V).term t).subst₂ (value h ξ v) (value h ξ w) :=
  term_subst p V t ((SubstBetween.id.consC v).consC w)

theorem term_pair (t : CTm (p.thread V) (.prod X Y :: Γ) ξ.c l q) :
    (p.annotations V).term (t.subst MSubst.pair) = ((p.annotations V).term t).subst MSubst.pair :=
  term_subst p V t .pair

theorem term_top (t : CTm (p.thread V) (Y :: Γ) ξ.c l q) (v : Tm S .pure (X :: ξ.ctx) Y) :
    (p.annotations V).term (t.substTop v) =
      ((p.annotations V).term t).substTop (value h (ξ.c (A := X)) v) :=
  term_subst p V t ((SubstBetween.wkC (ξ := ξ) (h := h) (X := X)).consC v)

theorem value_wk (v : Tm S .pure ξ.ctx Y) :
    value h (ξ.c (A := X)) v.wk = (value h ξ v).wk :=
  (RenBetween.wkC (ξ := ξ) (h := h) (X := X)).applyVal v

theorem value_pair (v : Tm S .pure ξ.ctx X) (w : Tm S .pure ξ.ctx Y) :
    value h ξ (.pair v w) = .pair (value h ξ v) (value h ξ w) := by
  unfold value
  generalize marks_ctx h ξ = e
  generalize (marks h ξ).ctx = Δ' at e ⊢
  cases e; simp only [Tm.map]

theorem value_inl (v : Tm S .pure ξ.ctx X) :
    value h ξ (.inl (B := Y) v) = .inl (value h ξ v) := by
  unfold value
  generalize marks_ctx h ξ = e
  generalize (marks h ξ).ctx = Δ' at e ⊢
  cases e; simp only [Tm.map]

theorem value_inr (v : Tm S .pure ξ.ctx Y) :
    value h ξ (.inr (A := X) v) = .inr (value h ξ v) := by
  unfold value
  generalize marks_ctx h ξ = e
  generalize (marks h ξ).ctx = Δ' at e ⊢
  cases e; simp only [Tm.map]

private theorem cast_z {Γ' Δ' : Ctx U} (e : Γ' = Δ') (Z : U.Ty) :
    congrArg (List.cons Z) e ▸ (Tm.var .z : Tm U .pure (Z :: Γ') Z) = Tm.var .z := by
  cases e; rfl

theorem value_z : value h (ξ.c (A := X)) (.var .z) = .var .z := by
  unfold value
  simp only [Tm.map, Var.map]
  exact cast_z (marks_ctx h ξ) (h.ty X)

theorem value_sz : value h ((ξ.c (A := X)).c (A := Y)) (.var (.s .z)) = .var (.s .z) := by
  change value h ((ξ.c (A := X)).c (A := Y)) (Tm.wk (.var .z)) = _
  rw [value_wk, value_z]; rfl

end Proofs

end SSA.SignatureTransport
