module

public import Silmaril.SSA.Krishnaswami.Model.Node.Thms
public import Silmaril.SSA.Krishnaswami.Model.RARefine.Thms

/-! Local replay on Neel Krishnaswami's well-formed RA stores.
New Silmaril proofs for *ssa-v2*, parallel §9.5(g). See NOTICES/KrishnaswamiSSA. -/

public section
namespace SSA.RAOrder.Proofs
open Nom SepAlg Machine RA

variable {A V X : Type} [DecidableEq A] [Infinite A] [Nominal A V] [Nominal A X]
  {c d : Tree (raSig A V).R X} {h g w : WStore A V}

/-- Replay a divergent path in another frame when it avoids that frame. -/
private theorem move_div {g' w' : WStore A V} (safe : ¬ (raW A V).Faults c h)
    (j : Join h g w) (j' : Join h g' w') (e : (raW A V).DivD (supp g') c w) :
    (raW A V).Diverges c w' := by
  refine ⟨fun t z => ∃ k u D, Join k g u ∧ Join k g' z ∧ ¬ (raW A V).Faults t k ∧
    supp g' ⊆ D ∧ (raW A V).DivD D t u, ⟨h, w, _, j, j', safe, le_rfl, e⟩, ?_⟩
  rintro t z ⟨k, u, D, ju, jz, ok, bound, dv⟩
  rcases dv.unfold with bot | ⟨B, t', u', st, dis, tail⟩
  · exact .inl bot
  obtain ⟨k', jk, _, ok'⟩ := raW_localInv.frame ⟨acts_true t, ok⟩ ju st
  obtain ⟨z', jz', st'⟩ := raW_localInv.move ⟨acts_true t, ok⟩ ju st jk jz
    (dis.mono_right bound)
  exact .inr ⟨B, t', z', st', k', u', D ∪ B, jk, jz', ok',
    bound.trans Finset.subset_union_left, tail⟩

theorem diverges_frame_iff (sc : Tree.FinSupp A c) (safe : ¬ (raW A V).Faults c h)
    (j : Join h g w) : (raW A V).Diverges c w ↔ (raW A V).Diverges c h := by
  obtain ⟨s, hs⟩ := sc
  exact ⟨fun dv => move_div safe j (join_emp h) (dv.divD raW_equivariant raW_noInvent hs _),
    fun dv => move_div safe (join_emp h) j (dv.divD raW_equivariant raW_noInvent hs _)⟩

/-- Add the same frame to alpha-equivalent exits. Its support stays free. -/
private theorem frame_outcome {k k' u u' : WStore A V} {x x' : X} {B B' : Finset A}
    (j : Join k g u) (j' : Join k' g u') (b : Disjoint B (supp g)) (b' : Disjoint B' (supp g))
    (eq : Res.mk B (x, k) = Res.mk B' (x', k')) :
    Res.mk B (x, u) = Res.mk B' (x', u') := by
  obtain ⟨π, pair, fix, free, bound⟩ := Res.exists_perm_of_mk_eq eq (supp g) b b'
  have ex : π • x = x' := congrArg Prod.fst pair
  have ek : π • k = k' := congrArg Prod.snd pair
  have jp := NomSepAlg.join_smul π j
  rw [ek, supp_supports g π fix] at jp
  refine Res.mk_eq_mk.mpr ⟨π, Prod.ext ex (join_func jp j'), ?_⟩
  intro a ha
  rw [supp_prod, WStore.w1 _ _ _ j, ← Finset.union_assoc, ← supp_prod] at ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact ⟨free a ha, bound a ha⟩
  · rw [fix a ha]
    exact ⟨fun _ => rfl, iff_of_false (Finset.disjoint_right.mp b ha)
      (Finset.disjoint_right.mp b' ha)⟩

theorem refines_iff_refAt (sc : Tree.FinSupp A c) (sd : Tree.FinSupp A d)
    (safe : ¬ (raW A V).Faults d h) :
    (raW A V).Refines c d {h} ↔ (raW A V).RefAt c d h := by
  refine ⟨fun r => r h rfl _ _ (join_emp h), fun r => ?_⟩
  obtain ⟨ok, exits, div⟩ := r.resolve_left safe
  rintro h rfl g w j
  refine .inr ⟨raW_persInv.not_faults ⟨acts_true _, ok⟩ j, ?_, fun dv =>
    (diverges_frame_iff sd safe j).mpr (div ((diverges_frame_iff sc ok j).mp dv))⟩
  rintro _ ⟨_, _, _, run, rfl⟩
  obtain ⟨B, x, u, e, eq⟩ := run.exitsD raW_equivariant (supp g)
  obtain ⟨k, l, jk, jl, el⟩ := raW_localInv.exitsD_move e ⟨acts_true _, ok⟩ j (join_emp h)
    (by rw [NomSepAlg.supp_emp]; simp)
  rw [join_func jl (join_emp k)] at el
  obtain ⟨_, _, _, ed, eqd⟩ := exits _ ⟨B, x, k, el.exits, rfl⟩
  obtain ⟨C, y, m, em, eqm⟩ := ed.exitsD raW_equivariant (supp g)
  obtain ⟨n, v, jn, jv, ev⟩ := raW_localInv.exitsD_move em ⟨acts_true _, safe⟩ (join_emp h) j
    em.disjoint
  rw [join_cancel jn (join_emp m)] at jv
  exact ⟨C, y, v, ev.exits, eq.trans (frame_outcome jk jv e.disjoint em.disjoint (eqd.trans eqm))⟩

end SSA.RAOrder.Proofs
