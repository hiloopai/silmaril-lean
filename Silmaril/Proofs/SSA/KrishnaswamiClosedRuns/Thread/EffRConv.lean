module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.EffRConv.Defs
public import Silmaril.SSA.RunEffects.DetSeq.Bounds.Thms
public import Silmaril.SSA.RunEffects.Reservation.Thms

/-! Silmaril's proof of Neel Krishnaswami's §7.13 (C) for a single deterministic witness. -/

public section

namespace SSA.V4b3f8f5b.SC.Pool.ConverseProofs

open Nom SepAlg Refinement
open _root_.SSA.Pool hiding DetR
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

-- No exit and no thread node on any remaining segment. In particular the
-- last thread cannot disappear, even when the observer moves.
private theorem remains {E : SSA.Pool.Env A W F X}
    {v w : Finset A × Cfg A S W F X × E.Q} (run : (sys M sem E).Reach v w)
    (live : v.2.1.pool.dom.Nonempty)
    (none : ∀ t e r, v.2.1.pool.val t = some (e, r) →
      ∃ K ⊆ v.1, M.EndsIn (fun _ => ∅) K e r.1) : w.2.1.pool.dom.Nonempty := by
  suffices w.2.1.pool.dom.Nonempty ∧ ∀ t e r, w.2.1.pool.val t = some (e, r) →
      ∃ K ⊆ w.1, M.EndsIn (fun _ => ∅) K e r.1 from this.1
  induction run with
  | refl => exact ⟨live, none⟩
  | tail _ tr ih =>
    rcases tr with st | ⟨_, mv⟩
    · cases st with
      | @mk D σ σ' q s B N z _ hst fresh =>
        obtain ⟨⟨e, r⟩, ht⟩ := FMap.mem_dom_iff.mp hst.mem_pool
        obtain ⟨K, sub, he⟩ := ih.2 s e r ht
        rcases Tree.cases e with rfl | ⟨x, rfl⟩ | ⟨⟨k, a⟩, κ, rfl⟩
        · exact (hst.not_bot ht).elim
        · exact he.ret.elim
        · cases k with
          | inr k => exact he.not_thr.elim
          | inl k =>
            obtain ⟨_, w, b, w', _, _, hj, ha, hj', hn, rfl⟩ := hst.base_inv ht
            have size : K ∪ supp w.1 ∪ supp (b, w') ⊆ D ∪ N ∪ supp z.1 := by
              rw [Finset.union_assoc, ← hn]
              exact (Finset.union_subset_union sub subset_rfl).trans Finset.subset_union_left
            refine ⟨⟨s, FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _)⟩, ?_⟩
            intro i e' r' hi
            simp only [Cfg.setThr, FMap.val_insert] at hi
            split_ifs at hi
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
              exact ⟨_, size, he.step hj.1 ha (fresh.mono_right (sub.trans Finset.subset_union_left)) hj'⟩
            · obtain ⟨L, hl, ends⟩ := ih.2 i e' r' hi
              exact ⟨L, (hl.trans Finset.subset_union_left).trans Finset.subset_union_left, ends⟩
    · cases mv with
      | mk _ _ move _ _ =>
        refine ⟨move.pool_eq ▸ ih.1, ?_⟩
        intro i e r hi
        obtain ⟨L, hl, ends⟩ := ih.2 i e r (move.pool_eq ▸ hi)
        exact ⟨L, (hl.trans Finset.subset_union_left).trans Finset.subset_union_left, ends⟩

variable (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hi : M.NoInvent) (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
  (h0 : ∀ a w, M.step a w ≠ some ∅)

include hw hm in
-- An end of a lifted base program forces a concrete exit on the owned state.
private theorem exit_of_end {b : Tree S.R X} (hb : Supports (↑D : Set A) b)
    (nf : ¬ M.Faults b p.1) {E : SSA.Pool.Env A W F X} {L : Finset A} {T : Tbl A W F}
    {t : A} {o : Option F} {q q' : E.Q} {σ : Cfg A S W F X}
    (sub : D ⊆ L) (done : Ends M sem E L (Cfg.one T t b.thrF p o) q σ q') :
    ∃ B x w, M.Exits b p.1 B x w := by
  by_contra missing
  have none : M.EndsIn (fun _ => ∅) D (Tree.thrF (Fml := F) b) p.1 := by
    intro K z w e
    rw [Tree.cut_thrF] at e
    obtain ⟨_, x, h, base, _⟩ := e.of_bind
    obtain ⟨B, _, exit⟩ := RunEffects.DetSeq.fresh_exit hw hm hb nf base
    exact (missing ⟨B, x, h, exit⟩).elim
  obtain ⟨empty, _, run⟩ := done
  have live := remains run ⟨t, FMap.mem_dom_of_eq_some (FMap.val_single_self _ _)⟩ (by
    intro i e r entry
    simp only [Cfg.one, FMap.val_single] at entry
    split_ifs at entry
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj entry)
    exact ⟨D, sub, none⟩)
  exact live.ne_empty empty

include hw hm he hi hs h0 in
theorem reverse_of_quiet (le : LeRet M sem D c d p) (det : SSA.Pool.DetR M sem D d p)
    (nd : ∀ K g t T o, D ⊆ K → Start (Env.quiet A W F X) K T t p o g →
      Fits sem (Cfg.one T t d p o) g →
      ¬ (sys M sem (Env.quiet A W F X)).Div (K, Cfg.one T t d p o, g)) :
    LeRet M sem D d c p := by
  by_cases start : HasStart S X sem D p
  · have nb := RunEffects.Reserved.DetR.nb hw he h0 hs le.valid'.sup det
    obtain ⟨s, b, hb, hd, up⟩ := det
    obtain ⟨L, g, t, T, o, sub, st, fit⟩ := (start.more s).quiet
    have dl := Finset.subset_union_left.trans sub
    obtain ⟨⟨K, σ, g'⟩, run, bot, rest⟩ := rest_of_not_div (nd L g t T o dl st (fit d))
    have empty : σ.pool.dom = ∅ := by
      by_contra live
      obtain ⟨v, step⟩ := NoFault.avoids_dead_iff.mp (RunEffects.Reserved.NbR.iff_nb.mp nb)
        _ L g t T o dl st (stopOk_empty o) (fit d) _ run.reach live bot
      exact rest v step
    have done := up.shows.ends _ L g t T o sub st (stopOk_empty o) (fit d) σ g' ⟨empty, K, run.reach⟩
    have one := hd _ rfl _ _ (join_emp p.1)
    obtain ⟨_, _, _, exit⟩ := exit_of_end hw hm hb one.1 sub done
    have acts : Machine.Acts M.PersAct b := Machine.Acts.mono (fun a _ => hm a) (Machine.acts_true b)
    have total := DeterministicPools.total_of_progress (sem := sem) (Sp := fun _ => ∅)
      hw acts h0 hb one.1 (one.of_exit exit).1
    have back := DeterministicPools.rigid_runs hw acts he hi hs hd total
      ((le.mono Finset.subset_union_left).trans up)
    exact (RunOrder.forget_ret_iff hw hs he le.valid'.sup le.valid.sup).mp (up.trans back)
  · exact LeR.of_not_hasStart start le.valid'.sup le.valid.sup

end SSA.V4b3f8f5b.SC.Pool.ConverseProofs
