module

public import Silmaril.Proofs.SSA.SignatureTransport.Labels

/-!
# Formula levels, observations, handles and locks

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

variable (P Q : CAssn (p.thread V) Γ)

theorem star : (p.annotations V).assn (P.star Q) =
    ((p.annotations V).assn P).star ((p.annotations V).assn Q) := rfl

theorem conj : (p.annotations V).assn (P.and Q) =
    ((p.annotations V).assn P).and ((p.annotations V).assn Q) := rfl

theorem wk : (p.annotations V).assn (P.wk (A := X)) = ((p.annotations V).assn P).wk := rfl

theorem func (R : Assn p.model.toInterpretation (X :: Γ)) (γ : D.env (h.ctx Γ))
    (hf : (R.fam (p.env Γ γ)).Functional) : (((p.annotations V).plain R).fam γ).Functional :=
  fun _ _ _ _ _ _ _ h₁ h₂ m₁ m₂ =>
    Function.LeftInverse.injective (TyDen.toMap_ofMap h.base D.base X) (hf h₁ h₂ m₁ m₂)

theorem fwk (F : FmlIn (p.thread V) Γ) :
    (p.annotations V).formula (F.wk (A := X)) = ((p.annotations V).formula F).wk := rfl

theorem fassn (F : FmlIn (p.thread V) Γ) :
    (p.annotations V).assn F.assn = ((p.annotations V).formula F).assn := rfl

theorem obs (m : WithTop ℕ) (O : Finset ℕ) :
    (p.annotations V).assn (Designated.Ref.obsA (p.thread V) Γ m O) =
      Designated.Ref.obsA V (h.ctx Γ) m O := rfl

theorem map_handle (v : Tm S .pure Γ (.base N.tid)) (F : FmlIn (p.thread V) Γ) :
    (p.annotations V).assn (handle v F) = handle (v.map h) ((p.annotations V).formula F) :=
  Assn.ext fun γ => congrArg
    (fun t => {q : LPart A W V.Fml | q.1 = hdl W (V.tidN.nm t) (F.at (p.env Γ γ)) ∧ q.2 = Obs.none})
    (eval p V v γ).symm

theorem map_cell (x : ℚ) (hx : 0 < x) (hy : x ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base N.lck)) (F : FmlIn (p.thread V) Γ) :
    (p.annotations V).assn (cellA x hx hy s v F) =
      cellA x hx hy s (v.map h) ((p.annotations V).formula F) :=
  Assn.ext fun γ => congrArg
    (fun t => {q : LPart A W V.Fml | q.1 = cell W (V.lckN.nm t) ⟨x, s, F.at (p.env Γ γ), hx, hy⟩ ∧
      q.2 = Obs.none ∧ Precise V.sem (F.at (p.env Γ γ))})
    (eval p V v γ).symm

end Proofs

end SSA.SignatureTransport
