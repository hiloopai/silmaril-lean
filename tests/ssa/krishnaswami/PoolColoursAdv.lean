module

public import Silmaril.SSA.KrishnaswamiPoolLiberal.Thms
public import tests.ssa.krishnaswami.PoolColours
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms

/-!
Neel Krishnaswami's finite advances at c93ed2c8, on the standard-heap
fork of PoolColours.lean. The whole pool stays fixed across both boundaries.
-/

@[expose] public section

namespace SSA.Std.PoolColoursClient

open Nom SepAlg Pool
open SC.Pool (Colours)
open scoped ProdAlg
noncomputable section

attribute [local instance] instSepAlgResource

abbrev advance := Colours.Adv M sem E body 0 forked

private theorem persistent : ∀ a, M.PersAct a :=
  Ref.ModelD16.mt_persAct (I := modelD16 ℕ) localActD16 Heap.w1

private theorem stop_ok : StopOk sem (fun _ => ∅) none := fun _ => rfl

private theorem body_supported : FunSupports (↑D : Set ℕ) body := by
  rintro π _ (x | y)
  · erw [body, launch, Tree.smul_node_mk]
    refine congrArg _ (funext ?_)
    rintro (i | _)
    · change π • Tree.ret (Sum.inr last) = Tree.ret (Sum.inr last)
      rw [Tree.smul_ret]; rfl
    · exact Tree.smul_stopT π
  · rw [body, Tree.smul_ret]; rfl

private theorem feedback_valid (d : Finset ℕ) (x : State) (p : Resource)
    (_ : D ⊆ d) (_ : Supports (↑d : Set ℕ) x) (h : (Sum.inr x, p) ∈ mid d) :
    ValidRuns M sem mid (fun _ => ∅) d (body x) p := by
  rcases h with h | h
  · obtain rfl := Sum.inr.inj h
    exact ValidRuns.ret (by intro π _; rw [Tree.smul_ret]; rfl) (fun _ _ => Or.inr rfl)
  · cases h

/-- One feedback and one exit give a strict extension. The child keeps its original colour. -/
theorem twoBoundaries :
    ∃ e a b : Entry, readings forked [e] ∧ Colours 0 forked [e] ∧
      e.2.2.1.pool.val 0 = some (Tree.ret (.inr last), handle) ∧
      advance [e] [a, b] ∧ readings forked [a, b] ∧ Colours 0 forked [a, b] ∧
      a.1 = e.1 ∧ b.1.x = last ∧ b.1.p = handle ∧ 1 ∈ a.2.2.1.pool.dom ∧
      0 ∉ a.2.2.1.pool.dom ∧ 0 ∉ b.2.2.1.pool.dom := by
  obtain ⟨e, hr, hc, _, head, child⟩ := afterFork
  obtain ⟨g, g', ha, hb, both, colours⟩ := Colours.snoc (L := []) Heap.w1 persistent
    mt_equivariantD16 mt_noInventD16 (thrD16 ℕ).sem_smul body_supported
    (fun _ _ _ h => h) stop_ok feedback_valid hr hc head
  obtain ⟨_, ha', hb', _, final, coloured⟩ := Colours.fin (L := [_]) both colours
    (y := PUnit.unit) (p' := handle) (FMap.val_single_self ..)
  refine ⟨e, _, _, hr, hc, head, ?_, final, coloured, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · exact Colours.Adv.snoc (L := []) (g₂ := g') head ha hb
      (Colours.Adv.fin (L := [_]) (FMap.val_single_self ..) ha' hb')
  · simpa [Cfg.dropThr, Cfg.dropTok] using child
  · simp [Cfg.dropThr, Cfg.dropTok]
  · simp [Cfg.dropThr, Cfg.dropTok]

/-- Readiness at feedback cannot be witnessed by leaving the reading unchanged. -/
theorem readyChanges :
    ∃ (e : Entry) (L : List Entry), readings forked [e] ∧ Colours 0 forked [e] ∧
      advance [e] L ∧ readings forked L ∧ Colours 0 forked L ∧ L ≠ [e] ∧
      ∀ b ∈ L.getLast?, ∀ r p, b.2.2.1.pool.val 0 ≠ some (Tree.ret r, p) := by
  obtain ⟨e, hr, hc, _, head, _⟩ := afterFork
  have st : Step M sem raised emp 0 ∅ ∅ done.2.1 := Step.ret (FMap.val_insert_self ..)
  obtain ⟨L, ha, hr', hc', guard⟩ := Colours.ready Heap.w1 persistent mt_equivariantD16
    mt_noInventD16 (thrD16 ℕ).sem_smul body_supported (fun _ _ _ h => h)
    stop_ok feedback_valid hr hc (fun _ h => st.ne_bot h rfl)
  exact ⟨e, L, hr, hc, ha, hr', hc', fun h => guard e (by simp [h]) _ _ head, guard⟩

/-- Start at feedback where the old step guard fails. The whole root publishes its handle. -/
theorem advanceAndPublish :
    ∃ (e : Entry) (L L' : List Entry), readings forked [e] ∧ Colours 0 forked [e] ∧
      e.2.2.1.pool.val 0 = some (Tree.ret (.inr last), handle) ∧
      advance [e] L ∧ readings forked L ∧ Colours 0 forked L ∧
      readings done L' ∧ Colours 0 done L' ∧ L'.map Prod.fst = L.map Prod.fst ∧
      (∃ K, L'.map Prod.fst = e.1 :: K) ∧ done.2.1.out.val 0 = some (.unit, handle) := by
  obtain ⟨e, hr, hc, _, head, _⟩ := afterFork
  obtain ⟨z, hz⟩ := hr.sound.here.fits
  have same : forked.1 ∪ ∅ ∪ supp z.1 = forked.1 := by
    rw [Finset.union_empty, Finset.union_eq_left.mpr (hr.known.supp_whole hz)]
  have st : Step M sem raised emp 0 ∅ ∅ done.2.1 := Step.ret (FMap.val_insert_self ..)
  obtain ⟨L, L', adv, hr₁, hc₁, hr', hc', pair⟩ := Colours.step_adv Heap.w1 persistent
    mt_equivariantD16 mt_noInventD16 (thrD16 ℕ).sem_smul body_supported
    (fun _ _ _ h => h) stop_ok feedback_valid hr hc hz st (Finset.disjoint_empty_left _)
  rw [same] at hr' hc'
  have starts : L'.map Prod.fst = L.map Prod.fst := by
    clear adv hr₁ hc₁ hr' hc'
    induction pair with
    | nil => rfl
    | cons h _ ih => exact congrArg₂ List.cons h.1 ih
  obtain ⟨K, hk⟩ := adv.starts
  exact ⟨e, L, L', hr, hc, head, adv, hr₁, hc₁, hr', hc', starts, ⟨K, starts.trans hk⟩,
    by simp [Cfg.putOut]⟩

/-- Immediate feedback forever fails the non-bottom hypothesis of Colours.ready. -/
theorem endlessFeedback :
    Tree.dagger (fun x : PUnit => Tree.ret (.inr x) : PUnit → Code (PUnit ⊕ PUnit)) .unit = ⊥ := by
  by_contra h
  obtain ⟨x, _, stop, _⟩ := Tree.dagger_ne_bot h
  exact stop x rfl

end
end SSA.Std.PoolColoursClient
