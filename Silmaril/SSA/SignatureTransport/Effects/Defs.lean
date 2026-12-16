module

public import Silmaril.SSA.SignatureTransport.Fields.Thms
import Silmaril.Proofs.SSA.SignatureTransport.PullEnv

/-!
# Restricting the complete concurrent effect algebra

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

namespace Restriction

variable (H : CEffAlg V)

/-- Pull back the entire concurrent algebra, including its substitution,
argument-independent bounds and predicate laws. -/
noncomputable def effects : CEffAlg (p.thread V) where
  E Γ := H.E (h.ctx Γ)
  one := H.one
  seq := H.seq
  join := H.join
  star := H.star
  par := H.par
  act f v := H.act (h.eop f) (argument h f v)
  observe := H.observe
  fork := H.fork
  newlock := H.newlock
  joinT v := H.joinT (v.map h)
  detach v := H.detach (v.map h)
  acquire v := H.acquire (v.map h)
  acquire1 v := H.acquire1 (v.map h)
  release v := H.release (v.map h)
  destroy v := H.destroy (v.map h)
  wk {Γ} {X} ε := H.wk (A := h.ty X) ε
  le P := H.le ((p.annotations V).assn P)
  pred := H.pred
  subst σ := H.subst (σ.map h)
  actAny f := H.actAny (h.eop f)
  joinAny := H.joinAny
  detachAny := H.detachAny
  acquireAny := H.acquireAny
  acquire1Any := H.acquire1Any
  releaseAny := H.releaseAny
  destroyAny := H.destroyAny
  pred_le π P := H.pred_le π ((p.annotations V).assn P)
  le_env hl hv := H.le_env hl (fun γ => hv (p.env _ γ))
  wk_bound {Γ} {X} P ε := H.wk_bound (Γ := h.ctx Γ) (A := h.ty X) ((p.annotations V).assn P) ε
  pred_wk {Γ} {X} π ε := H.pred_wk (A := h.ty X) π ε
  pred_seq := H.pred_seq
  pred_join := H.pred_join
  pred_star := H.pred_star
  pred_par := H.pred_par
  pred_one := H.pred_one
  pred_seq_mk := H.pred_seq_mk
  pred_join_mk := H.pred_join_mk
  pred_star_mk := H.pred_star_mk
  pred_par_mk := H.pred_par_mk
  pred_fork := H.pred_fork
  pred_newlock := H.pred_newlock
  ro_observe := H.ro_observe
  det_observe := H.det_observe
  nb_observe := H.nb_observe
  nb_fork := H.nb_fork
  nb_newlock := H.nb_newlock
  not_joinT π v := H.not_joinT π (v.map h)
  pred_detach π v := H.pred_detach π (v.map h)
  nb_detach v := H.nb_detach (v.map h)
  not_acquire π v := H.not_acquire π (v.map h)
  not_acquire1 π v := H.not_acquire1 π (v.map h)
  pred_release π v := H.pred_release π (v.map h)
  nb_release v := H.nb_release (v.map h)
  pred_destroy π v := H.pred_destroy π (v.map h)
  nb_destroy v := H.nb_destroy (v.map h)
  le_refl P := H.le_refl ((p.annotations V).assn P)
  seq_assoc P := H.seq_assoc ((p.annotations V).assn P)
  seq_assoc' P := H.seq_assoc' ((p.annotations V).assn P)
  one_seq P := H.one_seq ((p.annotations V).assn P)
  one_seq' P := H.one_seq' ((p.annotations V).assn P)
  seq_one P := H.seq_one ((p.annotations V).assn P)
  seq_one' P := H.seq_one' ((p.annotations V).assn P)
  le_join_left P := H.le_join_left ((p.annotations V).assn P)
  le_join_right P := H.le_join_right ((p.annotations V).assn P)
  join_seq P := H.join_seq ((p.annotations V).assn P)
  seq_join P := H.seq_join ((p.annotations V).assn P)
  one_le P := H.one_le ((p.annotations V).assn P)
  star_unfold P := H.star_unfold ((p.annotations V).assn P)
  par_assoc P := H.par_assoc ((p.annotations V).assn P)
  par_assoc' P := H.par_assoc' ((p.annotations V).assn P)
  par_comm P := H.par_comm ((p.annotations V).assn P)
  seq_le_par P := H.seq_le_par ((p.annotations V).assn P)
  par_seq P := H.par_seq ((p.annotations V).assn P)
  le_trans x y := H.le_trans x y
  join_le x y := H.join_le x y
  seq_mono x y := H.seq_mono x y
  par_mono x y := H.par_mono x y
  nb_act f v := H.nb_act (h.eop f) (argument h f v)
  act_congr P f v w hv := by
    exact H.act_congr ((p.annotations V).assn P) (h.eop f) _ _
      (fun γ hx => Proofs.cast_eq_val (h.esrc f).symm (Proofs.val_eq p V hv γ hx))
  act_le_any P f v := H.act_le_any ((p.annotations V).assn P) (h.eop f) (argument h f v)
  acquire1_le P v := H.acquire1_le ((p.annotations V).assn P) (v.map h)
  joinT_congr P v w hv := by
    exact H.joinT_congr ((p.annotations V).assn P) _ _ (Proofs.val_eq p V hv)
  joinT_le_any P v := H.joinT_le_any ((p.annotations V).assn P) (v.map h)
  detach_congr P v w hv := by
    exact H.detach_congr ((p.annotations V).assn P) _ _ (Proofs.val_eq p V hv)
  detach_le_any P v := H.detach_le_any ((p.annotations V).assn P) (v.map h)
  acquire_congr P v w hv := by
    exact H.acquire_congr ((p.annotations V).assn P) _ _ (Proofs.val_eq p V hv)
  acquire_le_any P v := H.acquire_le_any ((p.annotations V).assn P) (v.map h)
  acquire1_congr P v w hv := by
    exact H.acquire1_congr ((p.annotations V).assn P) _ _ (Proofs.val_eq p V hv)
  acquire1_le_any P v := H.acquire1_le_any ((p.annotations V).assn P) (v.map h)
  release_congr P v w hv := by
    exact H.release_congr ((p.annotations V).assn P) _ _ (Proofs.val_eq p V hv)
  release_le_any P v := H.release_le_any ((p.annotations V).assn P) (v.map h)
  destroy_congr P v w hv := by
    exact H.destroy_congr ((p.annotations V).assn P) _ _ (Proofs.val_eq p V hv)
  destroy_le_any P v := H.destroy_le_any ((p.annotations V).assn P) (v.map h)
  pred_subst π σ := H.pred_subst π (σ.map h)
  wk_eq ε := by rw [Proofs.subst_wk]; exact H.wk_eq ε
  le_subst σ _ _ _ hl := by rw [Proofs.assn_substS]; exact H.le_subst (σ.map h) hl
  subst_id ε := by rw [Proofs.subst_id]; exact H.subst_id ε
  subst_subst σ τ ε := by rw [Proofs.subst_comp]; exact H.subst_subst _ _ ε
  subst_act σ f v := by rw [H.subst_act, Proofs.arg_subst]
  subst_actAny σ f := H.subst_actAny (σ.map h) (h.eop f)
  subst_one σ := H.subst_one (σ.map h)
  subst_seq σ := H.subst_seq (σ.map h)
  subst_join σ := H.subst_join (σ.map h)
  subst_star σ := H.subst_star (σ.map h)
  subst_par σ := H.subst_par (σ.map h)
  subst_fork σ := H.subst_fork (σ.map h)
  subst_observe σ := H.subst_observe (σ.map h)
  subst_newlock σ := H.subst_newlock (σ.map h)
  subst_joinAny σ := H.subst_joinAny (σ.map h)
  subst_detachAny σ := H.subst_detachAny (σ.map h)
  subst_acquireAny σ := H.subst_acquireAny (σ.map h)
  subst_acquire1Any σ := H.subst_acquire1Any (σ.map h)
  subst_releaseAny σ := H.subst_releaseAny (σ.map h)
  subst_destroyAny σ := H.subst_destroyAny (σ.map h)
  subst_joinT σ v := by rw [H.subst_joinT, Tm.map_subst h v (Subst.map_over h σ)]
  subst_detach σ v := by rw [H.subst_detach, Tm.map_subst h v (Subst.map_over h σ)]
  subst_acquire σ v := by rw [H.subst_acquire, Tm.map_subst h v (Subst.map_over h σ)]
  subst_acquire1 σ v := by rw [H.subst_acquire1, Tm.map_subst h v (Subst.map_over h σ)]
  subst_release σ v := by rw [H.subst_release, Tm.map_subst h v (Subst.map_over h σ)]
  subst_destroy σ v := by rw [H.subst_destroy, Tm.map_subst h v (Subst.map_over h σ)]

end Restriction
end SSA.SignatureTransport
