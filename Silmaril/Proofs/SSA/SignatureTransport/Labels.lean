module

public import Silmaril.Proofs.SSA.SignatureTransport.Assertions

/-!
# Label types and well-founded ranks

New Silmaril work on Neel Krishnaswami's `ssa-v2`, concurrent model §5.14 and
theorems §6.6 (X1). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.SignatureTransport

open Designated.Ref Nom SepAlg
open SSA.Ref (TyDen EnvDen)
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S U : Sig} {B : S.BaseDes} {B' : U.BaseDes} {N : S.ThrDes}
  {h : S.Hom U} {D : Model A B' W}
  (p : Restriction h D B) (V : ThrModel D.toInterpretation (h.thr N))
  {Γ Δ : Ctx S} {X Y : S.Ty} {l : S.LTy}

namespace Proofs

theorem label_wk (L : LTyR (p.thread V).parts Γ l) :
    (p.annotations V).label (L.wk (A := X)) =
      ((p.annotations V).label L).wk (A := h.ty X) := by
  induction L with
  | prod _ _ hl hr => exact congrArg₂ LTyR.prod hl hr
  | _ => rfl

theorem label_star (L : LTyR (p.thread V).parts Γ l) (F : CAssn (p.thread V) Γ) :
    (p.annotations V).label (L.star F) =
      ((p.annotations V).label L).star ((p.annotations V).assn F) := by
  induction L with
  | prod _ _ hl hr => exact congrArg₂ LTyR.prod hl hr
  | _ => rfl

theorem label_and (L : LTyR (p.thread V).parts Γ l) (F : CAssn (p.thread V) Γ) :
    (p.annotations V).label (L.and F) =
      ((p.annotations V).label L).and ((p.annotations V).assn F) := by
  induction L with
  | prod _ _ hl hr => exact congrArg₂ LTyR.prod hl hr
  | _ => rfl

theorem label_seq (L : LTyR (p.thread V).parts Γ l) (φ : Fx) :
    (p.annotations V).label (L.seq φ) =
      ((p.annotations V).label L).seq φ := by
  induction L with
  | prod _ _ hl hr => exact congrArg₂ LTyR.prod hl hr
  | _ => rfl

theorem label_set (L : LTyR (p.thread V).parts Γ l) (φ : Fx) :
    (p.annotations V).label (L.set φ) =
      ((p.annotations V).label L).set φ := by
  induction L with
  | prod _ _ hl hr => exact congrArg₂ LTyR.prod hl hr
  | _ => rfl

theorem label_meet (L M : LTyR (p.thread V).parts Γ l) :
    (p.annotations V).label (L.meet M) =
      ((p.annotations V).label L).meet ((p.annotations V).label M) := by
  induction L with
  | prod _ _ hl hr => cases M; exact congrArg₂ LTyR.prod (hl _) (hr _)
  | _ => cases M; rfl

theorem label_ex (M : LTyR (p.thread V).parts (X :: Γ) l) :
    (p.annotations V).label M.ex = ((p.annotations V).label M).ex := by
  induction M with
  | top => rfl
  | prod _ _ hl hr => exact congrArg₂ LTyR.prod hl hr
  | arr Y P φ =>
    refine congrArg (fun Q => LTyR.arr (h.ty Y) Q φ) (Assn.ext fun γ => Set.ext fun w => ?_)
    exact exists_value p (fun x => w ∈ P.sat ((p.env Γ γ.1, x), TyDen.ofMap h.base D.base Y γ.2))

theorem sub {L M : LTyR (p.thread V).parts Γ l} (k : SubD L M) :
    SubD ((p.annotations V).label L) ((p.annotations V).label M) := by
  induction k with
  | arr hp he => exact .arr (entails p V hp) he
  | bot hp => exact .bot (entails p V hp)
  | prod _ _ hl hr => exact .prod hl hr
  | top => exact .top

theorem same_set {L M : LTyR (p.thread V).parts Γ l} (k : L.set Fx.none = M.set Fx.none) :
    ((p.annotations V).label L).set Fx.none = ((p.annotations V).label M).set Fx.none :=
  (label_set p V L _).symm.trans ((congrArg _ k).trans (label_set p V M _))

variable (ρ : p.model.ty X → p.model.ty X → Prop)
  (he : ∀ (π : FinPerm A) m n, ρ m n → ρ (π • m) (π • n))

def rank (m n : D.ty (h.ty X)) : Prop :=
  ρ (TyDen.ofMap h.base D.base X m) (TyDen.ofMap h.base D.base X n)

theorem rank_wf (hw : WellFounded ρ) : WellFounded (rank p ρ) :=
  InvImage.wf _ hw

include he in
theorem rank_eqv (π : FinPerm A) (m n : D.ty (h.ty X)) (hm : rank p ρ m n) :
    rank p ρ (π • m) (π • n) := by
  unfold rank
  rw [TyDen.ofMap_smul, TyDen.ofMap_smul]
  exact he π _ _ hm

theorem label_lower (M : LTyR (p.thread V).parts (X :: Γ) l) :
    (p.annotations V).label (M.lower (I := (p.thread V).parts) ρ he) =
      ((p.annotations V).label M).lower (I := V.parts) (rank p ρ) (rank_eqv p ρ he) := by
  induction M with
  | top => rfl
  | prod _ _ hl hr => exact congrArg₂ LTyR.prod hl hr
  | arr Y P φ =>
    refine congrArg (fun Q => LTyR.arr (h.ty Y) Q φ) (Assn.ext fun γ => Set.ext fun w => ?_)
    exact exists_value p (fun x => ρ x (TyDen.ofMap h.base D.base X γ.1.2) ∧
      w ∈ P.sat ((p.env Γ γ.1.1, x), TyDen.ofMap h.base D.base Y γ.2))

end Proofs

end SSA.SignatureTransport
