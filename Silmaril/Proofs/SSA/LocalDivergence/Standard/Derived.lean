module

public import Silmaril.SSA.LocalDivergence.Standard.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Standard.Labels
import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms
import Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Thms
import Silmaril.SSA.KrishnaswamiRevised.Conc.EqTEqUnif.Thms
import Silmaril.SSA.PoolBisim.Thms

/-!
# A square derived with the inner rules

Apply Neel Krishnaswami's uniformity theorem for typed thread equality
and the public comparison with pinned safety. P7 gives the pool result.
See NOTICES/KrishnaswamiSSA and docs/ssa/guides/ssa-krishnaswami-revised.md.
-/

namespace SSA.LocalDivergence.Standard.Proofs
open Nom Pool Ref SSA.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sig}
  {l k m m' : sig.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'}
  {s : CTm (thr A) Γ l (.lab k)} {h : CTm (thr A) Γ m' (.lab m)}
  {t : CTm (thr A) Γ (.prod k m) (.lab m)} {t' : CTm (thr A) Γ (.prod k m') (.lab m')}

private theorem revised (hs : CDer (specs A) (eff A) (ax A) (.lab .part L s K)) :
    CValidLabRev L s K := fun γ x p hx D hD hr =>
  (Machine.SafeDRev.iff_pinned thr_precise).mpr (valid hs γ x p hx D hD hr)

public theorem derived_fix (hp : h.Pure)
    (hs : CDer (specs A) (eff A) (ax A) (.lab .part L s K))
    (ht : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M) t M))
    (ht' : CDer (specs A) (eff A) (ax A) (.lab .part (.prod K M') t' M'))
    (hh : CDer (specs A) (eff A) (ax A) (.lab .part M' h M))
    (he : CDer (specs A) (eff A) (ax A) (.eqLab false (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M)) :
    CEqLab (poolEq A) L (.fix s t) (h.ssubst (.fix s t')) M := by
  have heq := CDer.sound_inner equivariant noInvent Heap.w1 w2 localAct specs_valid
    (EffGens.std equivariant noInvent Heap.w1 localAct specs_valid (eff A)) (teqEq A)
    sat_teqEq_inner keepsEff_teqEq he
  have hr := CEqLabRev.fixUnif equivariant Heap.w1
    (E := EqSemRev.ofTEq (thr A) equivariant noInvent Heap.w1)
    (EqSemRev.ofTEq_unif equivariant noInvent Heap.w1) hp (revised hs) (revised ht) (revised ht')
    (revised hh) (fun γ x p hx D hD hr =>
      ⟨monotone_namesPost _, monotone_const,
        (Machine.TEqRev.iff_pinned thr_precise).mpr (heq γ x p hx D hD hr).2.2⟩)
  intro γ x p hx D hD hrD
  have hb := (hr γ x p hx D hD hrD).2.2.toPinned
  exact ⟨hb.unfold.safe, hb.unfold.safe', hb.equivS Heap.w1 (Model.mt_persAct localAct Heap.w1)
    (Model.mt_equivariant equivariant) (Model.mt_noInvent noInvent Heap.w1) (thr A).sem_smul⟩

end SSA.LocalDivergence.Standard.Proofs
