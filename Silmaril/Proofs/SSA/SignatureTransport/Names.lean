module

public import Silmaril.Proofs.SSA.SignatureTransport.Labels

/-!
# Support of the exits of pure terms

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

/-- Read an exit of a mapped label type in the restricted model. -/
def back : (l : S.LTy) → D.lab (h.lty l) → p.model.lab l
  | .arr X, a => TyDen.ofMap h.base D.base X a
  | .prod k l, e => Sum.map (back k) (back l) e
  | .top, e => e.elim

def forth : (l : S.LTy) → p.model.lab l → D.lab (h.lty l)
  | .arr X, a => TyDen.toMap h.base D.base X a
  | .prod k l, e => Sum.map (forth k) (forth l) e
  | .top, e => e.elim

theorem forth_back : ∀ (l : S.LTy) (e : D.lab (h.lty l)), forth p l (back p l e) = e
  | .arr X, a => TyDen.toMap_ofMap h.base D.base X a
  | .prod k _, .inl e => congrArg Sum.inl (forth_back k e)
  | .prod _ l, .inr e => congrArg Sum.inr (forth_back l e)
  | .top, e => e.elim

theorem back_smul (π : FinPerm A) :
    ∀ (l : S.LTy) (e : D.lab (h.lty l)), back p l (π • e) = π • back p l e
  | .arr X, a => TyDen.ofMap_smul h.base D.base π X a
  | .prod k _, .inl e => congrArg Sum.inl (back_smul π k e)
  | .prod _ l, .inr e => congrArg Sum.inr (back_smul π l e)
  | .top, e => e.elim

theorem back_supp (e : D.lab (h.lty l)) : supp (𝔸 := A) (back p l e) = supp e := by
  apply Finset.Subset.antisymm (supp_map_subset _ (fun π => back_smul p π l) e)
  refine supp_subset fun π hp => ?_
  apply Function.LeftInverse.injective (forth_back p l)
  rw [back_smul, smul_eq_of_fixes_supp hp]

theorem label_at (L : LTyR (p.thread V).parts Γ l) (γ : D.env (h.ctx Γ)) (e : D.lab (h.lty l)) :
    ((p.annotations V).label L).at γ e = L.at (p.env Γ γ) (back p l e) := by
  induction L with
  | arr => rfl
  | prod _ _ hl hr => cases e with | inl x => exact hl x | inr x => exact hr x
  | top => exact e.elim

variable {ξ : Comp Γ} {q : S.CTy}

include V in
theorem eval_lg (v : Tm S .pure ξ.ctx X) (γ : D.env (h.ctx Γ)) :
    p.model.val v.lg (p.env Γ γ) = TyDen.ofMap h.base D.base X (D.val (value h ξ v).lg γ) := by
  rw [← value_lg]; exact (eval p V _ _).symm

def returns (l : S.LTy) (c : (p.thread V).Tr (p.model.lab l)) (c' : V.Tr (D.lab (h.lty l))) : Prop :=
  ∃ e, c = Tree.ret (back p l e) ∧ c' = Tree.ret e

def corresponds (l : S.LTy) : (q : S.CTy) → CSem (p.thread V) l q → CSem V (h.lty l) (h.cty q) → Prop
  | .reg, c, c' => returns p V l c c'
  | .lab k, t, t' => ∀ e, returns p V l (t (back p k e)) (t' e)

theorem returns_bind {k : S.LTy} {c c' f f'}
    (hc : returns p V k c c') (hf : corresponds p V l (.lab k) f f') :
    returns p V l (Tree.bind c f) (Tree.bind c' f') := by
  obtain ⟨e, rfl, rfl⟩ := hc
  simpa only [Tree.ret_bind] using hf e

/-- Pure annotated terms return related exits, even in a mixed computational
and ghost context. This only compares returns, so needs no tree simulation. -/
theorem pure_den {t : CTm (p.thread V) Γ ξ l q} (hp : t.Pure) (γ : D.env (h.ctx Γ)) :
    corresponds p V l q (t.den (p.env Γ γ)) (((p.annotations V).term t).den γ) := by
  induction hp with
  | stoup => exact fun e => ⟨e, rfl, rfl⟩
  | fst _ ih => exact fun e => ih γ (.inl e)
  | snd _ ih => exact fun e => ih γ (.inr e)
  | pair _ _ i j => intro e; cases e with | inl x => exact i γ x | inr x => exact j γ x
  | top => exact fun e => e.elim
  | lam _ ih => exact fun x => ih (γ, x)
  | app v _ ih =>
    simp only [Annotations.term, CTm.den, eval_lg p V]
    exact ih γ (D.val (value h _ v).lg γ)
  | let_ v _ ih =>
    simp only [Annotations.term, CTm.den, eval_lg p V]
    exact ih (γ, D.val (value h _ v).lg γ)
  | letpair v _ ih =>
    simp only [Annotations.term, CTm.den, eval_lg p V]
    exact ih ((γ, (D.val (value h _ v).lg γ).1), (D.val (value h _ v).lg γ).2)
  | case v _ _ i j =>
    simp only [Annotations.term, CTm.den, eval_lg p V]
    cases D.val (value h _ v).lg γ with
    | inl x => exact i (γ, x)
    | inr x => exact j (γ, x)
  | abort v => exact (p.model.val v.lg (p.env _ γ)).elim
  | @slet Γ ξ l k q t s _ _ i j =>
    cases q with
    | lab _ => exact fun e => returns_bind p V (j γ e) (i γ)
    | reg => exact returns_bind p V (j γ) (i γ)

theorem keepsNames {k : S.LTy} {t : CTm (p.thread V) Γ ξ l (.lab k)}
    {M : LTyR (p.thread V).parts Γ k} (hp : t.Pure) (hn : t.KeepsNames M) :
    ((p.annotations V).term t).KeepsNames ((p.annotations V).label M) := by
  intro γ e z w hw hz
  obtain ⟨a, hs, ht⟩ := pure_den p V hp γ e
  have ha := Tree.ret_inj (ht.symm.trans hz)
  subst a
  rw [label_at p V] at hw
  have hx := hn _ _ _ w hw hs
  rw [back_supp, back_supp] at hx
  exact hx.trans (Finset.union_subset_union
    (Finset.union_subset_union (supp_map_subset (p.env Γ) (fun π => p.env_smul π Γ) γ) (by rfl))
    (by rfl))

end Proofs

end SSA.SignatureTransport
