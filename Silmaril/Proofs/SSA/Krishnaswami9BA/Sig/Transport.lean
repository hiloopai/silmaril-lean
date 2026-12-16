module

public import Silmaril.SSA.Krishnaswami9BA.Sig.Transport.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Sig/Transport.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

variable {S S' : Sig}

namespace ETm

variable {tid lck : S.Base} {Γ : Ctx S} {L : S.LTy} {A A' B : S.Ty}

theorem proof_map_choice (h : Sig.Hom S S') (F : S.Flip) (e e' : ETm S tid lck Γ L .reg) :
    (choice F e e').map h = choice (h.flip F) (e.map h) (e'.map h) := by
  show ETm.op (h.eop F.op) (Tm.castTy (h.esrc F.op).symm (F.unit.map h))
    (castHead (h.etrg F.op).symm (.case (F.scrut.map h) ((e.wk.wk).map h) ((e'.wk.wk).map h))) = _
  rw [Sig.Flip.unit_map, map_wk, map_wk, map_wk, map_wk, Sig.Flip.scrut, Tm.map_castTy]
  exact congrArg _ (castHead_case_scrut (h.etrg F.op) (congrArg h.ty F.trg) (h.flip F).trg _ _)

end ETm

namespace FlipAx

variable {tid lck : S.Base} {Γ : Ctx S} {L : S.LTy}

theorem proof_commute_cast {F : S.Flip} (g : S.EOp) {A B : S.Ty} (eA : S.etrg g = A)
    (eB : S.etrg F.op = B) (u : Tm S .pure Γ (S.esrc g))
    (e : ETm S tid lck (A :: B :: Γ) L .reg) :
    FlipAx F tid lck
      (.op F.op F.unit (ETm.castHead eB.symm (.op g (u.wk (B := B)) (ETm.castHead eA.symm e))))
      (.op g u (ETm.castHead eA.symm
        (.op F.op F.unit (ETm.castHead eB.symm (e.ren Ren.swap))))) := by
  subst eA eB
  exact FlipAx.commute g u e

theorem proof_map (h : Sig.Hom S S') {F : S.Flip} {e e' : ETm S tid lck Γ L .reg}
    (H : FlipAx F tid lck e e') :
    FlipAx (h.flip F) (h.base tid) (h.base lck) (e.map h) (e'.map h) := by
  cases H with
  | discard =>
    show FlipAx _ _ _ (ETm.op (h.eop F.op) (Tm.castTy (h.esrc F.op).symm (F.unit.map h))
      (ETm.castHead (h.etrg F.op).symm ((e'.wk).map h))) (e'.map h)
    rw [Sig.Flip.unit_map, ETm.map_wk, ETm.castHead_wk]
    exact FlipAx.discard (F := h.flip F) (e'.map h)
  | swap e e' =>
    simpa only [ETm.proof_map_choice] using FlipAx.swap (F := h.flip F) (e.map h) (e'.map h)
  | assoc e₁ e₂ e₃ =>
    simpa only [ETm.proof_map_choice] using
      FlipAx.assoc (F := h.flip F) (e₁.map h) (e₂.map h) (e₃.map h)
  | commute g u e =>
    show FlipAx _ _ _
      (ETm.op (h.eop F.op) (Tm.castTy (h.esrc F.op).symm (F.unit.map h))
        (ETm.castHead (h.etrg F.op).symm
          (ETm.op (h.eop g) (Tm.castTy (h.esrc g).symm ((u.wk).map h))
            (ETm.castHead (h.etrg g).symm (e.map h)))))
      (ETm.op (h.eop g) (Tm.castTy (h.esrc g).symm (u.map h))
        (ETm.castHead (h.etrg g).symm
          (ETm.op (h.eop F.op)
            (Tm.castTy (h.esrc F.op).symm ((F.unit (Γ := S.etrg g :: Γ)).map h))
            (ETm.castHead (h.etrg F.op).symm ((e.ren Ren.swap).map h)))))
    rw [Sig.Flip.unit_map, Sig.Flip.unit_map, Tm.map_wk, ETm.map_ren h e Ren.Over.swap]
    have e1 : Tm.castTy (h.esrc g).symm ((u.map h).wk (B := h.ty (S.etrg F.op))) =
        (Tm.castTy (h.esrc g).symm (u.map h)).wk := (Tm.ren_castTy _ _ _).symm
    rw [e1]
    exact proof_commute_cast (F := h.flip F) (h.eop g) (h.etrg g) (h.etrg F.op) _ (e.map h)

end FlipAx

namespace EEqv

variable {tid lck : S.Base}
  {Ax : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S tid lck Γ L .reg → ETm S tid lck Γ L .reg → Prop}
  {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {A A' : S.Ty}

theorem proof_castHead (e : A = A') {u u' : ETm S tid lck (A :: Γ) L P} (H : EEqv Ax u u') :
    EEqv Ax (ETm.castHead e u) (ETm.castHead e u') := by
  subst e
  exact H

theorem proof_castNames {tid' lck' : S.Base} (ht : tid = tid') (hl : lck = lck')
    {Ax' : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S tid' lck' Γ L .reg → ETm S tid' lck' Γ L .reg → Prop}
    (hA : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm S tid lck Γ L .reg}, Ax e e' →
      Ax' (ETm.castNames ht hl e) (ETm.castNames ht hl e'))
    {u u' : ETm S tid lck Γ L P} (H : EEqv Ax u u') :
    EEqv Ax' (ETm.castNames ht hl u) (ETm.castNames ht hl u') := by
  subst ht hl
  exact H.mono hA

theorem proof_map (h : Sig.Hom S S')
    {Ax' : ∀ {Γ : Ctx S'} {L : S'.LTy}, ETm S' (h.base tid) (h.base lck) Γ L .reg →
      ETm S' (h.base tid) (h.base lck) Γ L .reg → Prop}
    (hA : ∀ {Γ : Ctx S} {L : S.LTy} {e e' : ETm S tid lck Γ L .reg}, Ax e e' →
      Ax' (e.map h) (e'.map h))
    {u u' : ETm S tid lck Γ L P} (H : EEqv Ax u u') : EEqv Ax' (u.map h) (u'.map h) := by
  induction H with
  | refl u => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | fst_congr _ ih => exact .fst_congr ih
  | snd_congr _ ih => exact .snd_congr ih
  | pair_congr _ _ ih₁ ih₂ => exact .pair_congr ih₁ ih₂
  | lam_congr _ ih => exact .lam_congr ih
  | fix_congr _ _ ih₁ ih₂ => exact .fix_congr ih₁ ih₂
  | app_congr _ hv ih => exact .app_congr ih (hv.map h)
  | let_congr hv _ ih => exact .let_congr (hv.map h) ih
  | op_congr f hv _ ih => exact .op_congr _ ((hv.map h).castTy _) (ih.proof_castHead _)
  | letpair_congr hv _ ih => exact .letpair_congr (hv.map h) ih
  | case_congr hv _ _ ih₁ ih₂ => exact .case_congr (hv.map h) ih₁ ih₂
  | abort_congr hv => exact .abort_congr (hv.map h)
  | slet_congr _ _ ih₁ ih₂ => exact .slet_congr ih₁ ih₂
  | arr_beta r v =>
    simpa only [ETm.map, ETm.map_subst₁] using EEqv.arr_beta (Ax := Ax') (r.map h) (v.map h)
  | arr_eta t =>
    simpa only [ETm.map, ETm.map_wk, Tm.map, Var.map] using EEqv.arr_eta (Ax := Ax') (t.map h)
  | fst_pair t s => exact .fst_pair _ _
  | snd_pair t s => exact .snd_pair _ _
  | pair_eta t => exact .pair_eta _
  | top_eta t => exact .top_eta _
  | letpair_beta v w r =>
    simpa only [ETm.map, Tm.map, ETm.map_subst₂] using
      EEqv.letpair_beta (Ax := Ax') (v.map h) (w.map h) (r.map h)
  | letpair_eta v r =>
    simpa only [ETm.map, ETm.map_subst₁, ETm.map_subst_pair] using
      EEqv.letpair_eta (Ax := Ax') (v.map h) (r.map h)
  | case_beta_l v r₁ r₂ =>
    simpa only [ETm.map, Tm.map, ETm.map_subst₁] using
      EEqv.case_beta_l (Ax := Ax') (v.map h) (r₁.map h) (r₂.map h)
  | case_beta_r v r₁ r₂ =>
    simpa only [ETm.map, Tm.map, ETm.map_subst₁] using
      EEqv.case_beta_r (Ax := Ax') (v.map h) (r₁.map h) (r₂.map h)
  | case_eta v r =>
    simpa only [ETm.map, Tm.map, Var.map, ETm.map_subst₁, ETm.map_substTop] using
      EEqv.case_eta (Ax := Ax') (v.map h) (r.map h)
  | zero_eta v r =>
    simpa only [ETm.map, ETm.map_subst₁] using EEqv.zero_eta (Ax := Ax') (v.map h) (r.map h)
  | let_beta v r =>
    simpa only [ETm.map, ETm.map_subst₁] using EEqv.let_beta (Ax := Ax') (v.map h) (r.map h)
  | slet_beta t u =>
    simpa only [ETm.map, ETm.map_ssubst] using EEqv.slet_beta (Ax := Ax') (t.map h) (u.map h)
  | fix_beta s t =>
    simpa only [ETm.map, ETm.map_ssubst] using EEqv.fix_beta (Ax := Ax') (s.map h) (t.map h)
  | fix_nat s u t =>
    simpa only [ETm.map, ETm.map_ssubst] using
      EEqv.fix_nat (Ax := Ax') (s.map h) (u.map h) (t.map h)
  | fix_diag s t =>
    simpa only [ETm.map, ETm.map_ssubst] using EEqv.fix_diag (Ax := Ax') (s.map h) (t.map h)
  | fix_unif s h₀ t t' hp _ ih =>
    simp only [ETm.map, ETm.map_ssubst] at ih
    simpa only [ETm.map, ETm.map_ssubst] using
      EEqv.fix_unif (Ax := Ax') (s.map h) (h₀.map h) (t.map h) (t'.map h) (hp.map h) ih
  | fork_congr _ _ ih₁ ih₂ => exact .fork_congr ih₁ ih₂
  | join_congr hv _ ih => exact .join_congr (hv.map h) ih
  | detach_congr hv _ ih => exact .detach_congr (hv.map h) ih
  | newlock_congr _ ih => exact .newlock_congr ih
  | acquire_congr hv _ ih => exact .acquire_congr (hv.map h) ih
  | release_congr hv _ ih => exact .release_congr (hv.map h) ih
  | destroy_congr hv _ ih => exact .destroy_congr (hv.map h) ih
  | ax σ hax =>
    rw [ETm.map_subst h _ (Subst.map_over h σ), ETm.map_subst h _ (Subst.map_over h σ)]
    exact .ax _ (hA hax)

end EEqv

namespace ESig.Hom

variable {E E' : ESig}

theorem proof_eqv (h : ESig.Hom E E') {Γ : Ctx E.sig} {L : E.sig.LTy} {P : E.sig.CTy}
    {e e' : E.Tm Γ L P} (H : E.Eqv e e') : E'.Eqv (h.map e) (h.map e') :=
  EEqv.proof_castNames h.tid_eq h.lck_eq
    (Ax := fun {Γ L} (a b : ETm E'.sig (h.base E.tid) (h.base E.lck) Γ L .reg) =>
      E'.EAx (ETm.castNames h.tid_eq h.lck_eq a) (ETm.castNames h.tid_eq h.lck_eq b))
    (fun hab => hab) (EEqv.proof_map h.toHom (fun hax => h.ax hax) H)

end ESig.Hom

end SSA
