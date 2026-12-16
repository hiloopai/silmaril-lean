module

public import Silmaril.Proofs.SSA.RAVPool.Footprint

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F] [Nominal A X]
  {M : Machine A S W}
  {H : Over M U} {sem : F → Set (Part A W F)} {s s' : Cfg A S W F X}
  {g : Part A W F} {t : A} {r r' : Store A U} {D B N : Finset A}

omit [Nominal A X] in
theorem project (h : Next H sem s g t r B N s' r') : Step M sem s g t B N s' := by
  cases h with
  | control hs _ _ => exact hs
  | base ht hf hj _ _ he hz ha hq =>
    obtain ⟨act, _⟩ := H.act_erase _ _ _ _ _ _ _ _ ha
    have out := H.erase_join hq
    rw [hz] at act
    rw [he] at out
    exact .base ht hf hj act out

theorem base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF A F S).R ⟨.inl k, v⟩ → Tree (thrSigF A F S).R X}
    {p e z : Part A W F} {b : S.Ret k} {w h : W}
    (ht : s.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p))
    (hf : BigJoin (s.part g) (s.slots.erase (.thr t)) e) (hj : Join p e z)
    (ha : M.ActStep ⟨k, v⟩ z.1 B b w) (hq : Join h e.1 w)
    (good : GoodRev M sem D s g) (hr : Aligned H D (footprint s g) r) (hd : Disjoint B D) :
    ∃ r', Next H sem s g t r B (supp z.1 ∪ supp (b, w)) (s.setThr t (κ b) (h, p.2)) r' ∧
      Aligned H (D ∪ (supp z.1 ∪ supp (b, w))) (footprint (s.setThr t (κ b) (h, p.2)) g) r' := by
  have hs := (good.safe _ _ _ ht).unfold
  have hv' := Tree.supports_node_arg hs.sup
  have hv : supp (𝔸 := A) v ⊆ D := supports_iff_supp.mp hv'
  have hc := hr (.thr t)
  have ep : H.erase (r (.thr t)).1 = p.1 := hc.erase.trans (congrArg Prod.fst (Cfg.part_thr_of ht))
  obtain ⟨n, hn, en⟩ := product hr hf
  have hpe := hj.1
  rw [← ep, ← en] at hpe
  obtain ⟨m, hm, em⟩ := H.join_of_erase hpe
  have hnD := hn.supp_subset H.w1 (fun i _ => (hr i).mem)
  have hmD := (H.w1 _ _ _ hm).subset.trans (Finset.union_subset hc.mem hnD)
  have safe : M.step ⟨k, v⟩ (H.erase (r (.thr t)).1) ≠ none := by
    rw [ep]
    exact (hs.base k v κ rfl _ _ (join_emp _)).1
  obtain ⟨V, m', ha', ew⟩ := H.act_lift k v _ _ (H.act_safe k v hc.cur hm safe)
    B b w (em.symm ▸ ha) (hd.mono_right hv) (hd.mono_right hc.view) (hd.mono_right hmD)
  obtain ⟨x, hx, cx, hV, hX⟩ := H.act_cur k v hc.cur hm safe B b V m' ha'
  have ex : H.erase x = h := by
    have hx' := H.erase_join hx
    rw [en, ew] at hx'
    exact join_cancel hx' hq
  let D' := D ∪ (supp z.1 ∪ supp (b, w))
  have incl : D ⊆ D' := Finset.subset_union_left
  have hb : supp (𝔸 := A) b ⊆ D' := by
    unfold D'; rw [supp_prod]
    exact Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have h0 := Finset.union_subset (hv.trans incl) (hc.view.trans incl)
  have new : Current H D' h (x, V) := ⟨ex, cx,
    hX.trans (Finset.union_subset (Finset.union_subset h0 (hc.mem.trans incl)) hb),
    hV.trans (Finset.union_subset h0 hb)⟩
  refine ⟨Function.update r (.thr t) (x, V), ?_, ?_⟩
  · rw [← ew, ← ex]; exact .base ht hf hj hn hm en em ha' hx
  · rw [setThr]; exact put (mono hr incl) (.thr t) new

end SSA.RAV.OpenPool.Proofs
