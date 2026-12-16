module

public import Silmaril.SSA.EffectResults.Defs

public section
universe u
namespace SSA.EffectResults.Proofs
open Nom SepAlg Machine Ref
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W] [Nominal A X]
  {M : Machine A S W} {w w' : W} {s s' : St A S X} {B D : Finset A}

variable {F : Type u} [Nominal A F] {t : Tree (thrSigF A F S).R X}

/-- The annotations may contain names absent from the scheduler. -/
structure Match (M : Machine A S W) (D : Finset A) (t : Tree (thrSigF A F S).R X)
    (s : St A S X) (w : W) : Prop where
  sup : Supports (↑D : Set A) t
  init : s = St.init (Tree.forget t)
  ends : M.EndsIn (fun _ => Set.univ) D t w

namespace Match

theorem main (h : Match M D t s w) : s.tree Thr.main = some (Tree.forget t) := by
  rw [h.init, St.tree_init_main ⟨_, Tree.forget_supports h.sup⟩]

private theorem only_main (h : Match M D t s w) {i : Thr A} {r}
    (ht : s.tree i = some r) : i = Thr.main := by
  have hi := St.mem_threads.mpr ⟨r, ht⟩
  rwa [h.init, St.threads_init, Finset.mem_singleton] at hi

theorem solo (h : Match M D t s w) : Solo s := by
  refine ⟨by rw [h.init, St.thr_init], by rw [h.init, St.lk_init], ?_⟩
  intro i k v κ hn
  rw [h.only_main hn, h.main] at hn
  obtain ⟨_, _, rfl, _⟩ := Tree.forget_eq_node (Option.some.inj hn)
  exact h.ends.not_thr

theorem bot (h : Match M D t s w) :
    (∃ i, s.tree i = some ⊥) ↔ Tree.cut t = ⊥ := by
  constructor
  · rintro ⟨_, ht⟩
    rw [h.only_main ht, h.main] at ht
    have hb : t = ⊥ := Tree.mapSig_eq_bot_iff.mp (Option.some.inj ht)
    rw [hb, Tree.cut_bot]
  · intro hc
    exact ⟨Thr.main, by rw [h.main, Tree.cut_eq_bot hc, Tree.forget_bot]⟩

theorem done {x : X} (h : Match M D t s w) : s.Done x ↔ Tree.cut t = Tree.ret (.inl x) := by
  constructor
  · intro hd
    have he := Option.some.inj (h.main.symm.trans (St.done_iff.mp hd).1)
    rw [Tree.forget_eq_ret he, Tree.cut_ret]
  · intro hc
    have he : t = Tree.ret x := Tree.cut_eq_ret h.sup hc
    refine ⟨?_, fun _ _ hx => ?_⟩
    · have ht := h.main
      rw [St.tree_main, he, Tree.forget_ret] at ht
      exact Option.some.inj ht
    · rw [h.solo.1, FMap.val_empty] at hx
      cases hx

private theorem state_support (h : Match M D t s w) : supp (𝔸 := A) s ⊆ D := by
  rw [h.init]
  apply supp_subset
  intro π hπ
  change St.mk (π • Tree.fs A (Tree.forget t)) (π • FMap.empty) (π • FMap.empty) = _
  rw [Tree.smul_fs, Tree.forget_supports h.sup π hπ, FMap.smul_empty, FMap.smul_empty]
  rfl

private theorem next {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree (thrSigF A F S).R X} {b : S.Ret k}
    (h : Match M D (Tree.node ⟨.inl k, v⟩ κ) s w)
    (ha : M.ActStep ⟨k, v⟩ w B b w') (hd : Disjoint B D) :
    Match M (D ∪ supp w ∪ supp (b, w')) (κ b) (s.setTree Thr.main (Tree.forget (κ b))) w' := by
  have hb : supp (𝔸 := A) b ⊆ D ∪ supp w ∪ supp (b, w') := by
    rw [supp_prod]
    exact Finset.subset_union_left.trans Finset.subset_union_right
  have hs : Supports (↑(D ∪ supp w ∪ supp (b, w')) : Set A) b := supports_mono hb (supp_supports b)
  refine ⟨Tree.supports_sub_of_supports h.sup (Finset.subset_union_left.trans Finset.subset_union_left)
    hs, ?_, h.ends.step (join_emp w) ha hd (join_emp w')⟩
  rw [h.init]
  rfl

theorem forward (h : Match M D t s w) (hs : M.PoolStep s w B s' w') (hd : Disjoint B D) :
    ∃ D' t', M.Step (Tree.cut t) w B (Tree.cut t') w' ∧ Match M D' t' s' w' := by
  cases hs with
  | @base i k v κ _ _ _ b ht ha _ =>
    obtain rfl := h.only_main ht
    obtain ⟨_, κ', rfl, rfl, rfl⟩ := Tree.forget_eq_node (Option.some.inj (h.main.symm.trans ht))
    refine ⟨_, κ' b, ?_, h.next ha hd⟩
    obtain ⟨O, he, hm, hb, hw⟩ := ha
    exact ⟨_, _, O, b, Tree.cut_node _ _ _, he, hm, hb, ⟨_, Tree.supports_cut h.sup, hd⟩, hw, rfl⟩
  | fork ht _ _ | join ht _ | detach ht _ | newlock ht _ _ | acquire ht _ | release ht _ | destroy ht _ =>
    exact (h.solo.2.2 _ _ _ _ ht).elim

theorem backward {N : Finset A} {r} (h : Match M D t s w)
    (hs : M.StepN (Tree.cut t) w B N r w') (hd : Disjoint B D) :
    ∃ s' t', M.PoolStep s w B s' w' ∧ Match M (D ∪ supp w ∪ N) t' s' w' ∧ Tree.cut t' = r := by
  obtain ⟨a, κ, O, b, ht, he, hm, hb, _, hw, rfl, rfl⟩ := hs
  rcases Tree.thr_cases t with rfl | ⟨x, rfl⟩ | ⟨k, v, κ', rfl⟩ | ⟨k, v, κ', rfl⟩
  · rw [Tree.cut_bot] at ht
    exact (Tree.bot_ne_node _ _ ht).elim
  · rw [Tree.cut_ret] at ht
    exact (Tree.ret_ne_node _ _ _ ht).elim
  · rw [Tree.cut_node] at ht
    obtain rfl := Tree.node_act_inj ht
    obtain rfl := Tree.node_inj ht
    have ha : M.ActStep ⟨k, v⟩ w B b w' := ⟨O, he, hm, hb, hw⟩
    have hn := h.main.trans (congrArg some (Tree.forget_node (S := S) (.inl k) v κ'))
    exact ⟨_, κ' b, .base hn ha (hd.mono_right h.state_support), h.next ha hd, rfl⟩
  · exact h.ends.not_thr.elim

end Match

end
end SSA.EffectResults.Proofs
