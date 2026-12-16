module

public import Silmaril.SSA.FairPools.CSL.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolClosed.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-! Local rules for the release, fork and machine nodes. -/

public section
universe u
namespace SSA.FairPools.CSL.Proofs
open Nom Pool SepAlg
open scoped Pointwise ProdAlg
variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {G : Cfg A S W F X → Prop}
  {g p : Part A W F} {σ τ : Cfg A S W F X} {D B N : Finset A}
  {t s ℓ : A} {c : Tree (thrSigF A F S).R X} {n k : ℕ}
  {e : Execution M sem g X}

/-- The release clause of safety provides a held cell. It embeds in
the whole by the product of all slots. Agreement then forces the
shared table to record that same lock as held. -/
theorem held {κ} (hg : Good M sem D σ g)
    (ht : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p)) :
    ∃ R, σ.lk.val ℓ = some (R,.held) := by
  obtain ⟨z,hf⟩ := hg.fits
  obtain ⟨cl,_,_,_,hh,hj,_⟩ := (hg.safe _ _ _ ht).unfold.release ℓ κ rfl
  obtain ⟨E,_,he⟩ := hf.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at he
  have sub := (Sub.of_join_right hj).trans (Sub.of_join_left he)
  obtain ⟨cz,hz,_⟩ := cell_sub sub
  have hu := (cell_sub_fml sub hz).2 hh
  rw [hf.agree.cells,Option.map_eq_some_iff] at hz
  obtain ⟨⟨R,l⟩,hl,rfl⟩ := hz
  cases l with
  | free _ => cases hu
  | held => exact ⟨R,hl⟩

theorem release {κ : (thrSigF A F S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF A F S).R X} :
    Duty M sem (Published sem ℓ) 1 t (Tree.node ⟨.inr .release, ℓ⟩ κ) p := by
  refine ⟨⟨_,_,rfl,by intro h; cases h⟩,fun g D σ hg ht _ => ?_⟩
  obtain ⟨R,hl⟩ := held hg ht
  obtain ⟨_,hf⟩ := hg.fits
  obtain ⟨_,_,hr⟩ := can_release hf ht (hg.safe _ _ _ ht) hl
  refine ⟨⟨_,_,_,hr,Finset.disjoint_empty_left _⟩,fun _ _ _ hs _ => ?_⟩
  obtain ⟨r,_,_,_,_,ha,rfl⟩ := hs.release_inv ht
  obtain ⟨cl,_,_,_,_,_,hm,_,_,rfl⟩ := ha.release_inv
  exact .inl ⟨cl.fml,r,FMap.val_insert_self _ _ _,hm⟩

theorem ready_fork {P Q : F} {κ : (thrSigF A F S).R ⟨.inr .fork, (P,Q)⟩ → Tree (thrSigF A F S).R X}
    (hg : Good M sem D σ g) (ht : σ.pool.val t = some (Tree.node ⟨.inr .fork, (P,Q)⟩ κ,p)) :
    Ready M sem g D σ t := by
  obtain ⟨z,hz⟩ := hg.fits
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (D ∪ σ.pool.dom ∪ σ.out.dom ∪ σ.th.dom ∪ z.2.2.2.dom)
  simp only [Finset.mem_union,not_or] at ha
  obtain ⟨⟨⟨⟨hD,hp⟩,ho⟩,hu⟩,hv⟩ := ha
  obtain ⟨_,_,hr⟩ := can_fork hz ht (hg.safe _ _ _ ht) hp ho (FMap.not_mem_dom_iff.mp hu) hv
  exact ⟨_,_,_,hr,Finset.disjoint_singleton_left.mpr hD⟩

theorem fork {P Q : F} {κ : (thrSigF A F S).R ⟨.inr .fork, (P,Q)⟩ → Tree (thrSigF A F S).R X}
    (child : ∀ a pc pp, a ≠ t → pc ∈ sem P → Join pc pp p →
      Duty M sem G n a (κ (.inr PUnit.unit)) pc) :
    Duty M sem G (n+1) t (Tree.node ⟨.inr .fork, (P,Q)⟩ κ) p := by
  refine ⟨⟨_,_,rfl,by intro h; cases h⟩,fun g D σ hg ht _ => ?_⟩
  refine ⟨ready_fork hg ht,fun _ _ _ hs _ => ?_⟩
  obtain ⟨pc,pp,pp',_,a,T,_,_,_,hc,hj,hn,_,_,_,_,rfl⟩ := hs.fork_inv ht
  have ne : a ≠ t := fun h => hn (h.symm ▸ FMap.mem_dom_of_eq_some ht)
  refine .inr ⟨a,_,pc,?_,child a pc pp ne hc hj⟩
  exact (FMap.val_insert_of_ne _ ne _).trans (FMap.val_insert_self _ _ _)

theorem base {b : S.Kind} {v : S.Arg b}
    {κ : (thrSigF A F S).R ⟨.inl b, v⟩ → Tree (thrSigF A F S).R X}
    (can : ∀ E z D, Join p E z → ∃ B r w, M.ActStep ⟨b,v⟩ z.1 B r w ∧ Disjoint B D)
    (after : ∀ E z B r w h, Join p E z → M.ActStep ⟨b,v⟩ z.1 B r w → Join h E.1 w →
      (∀ σ, σ.pool.val t = some (κ r,(h,p.2)) → G σ) ∨ Duty M sem G n t (κ r) (h,p.2)) :
    Duty M sem G (n+1) t (Tree.node ⟨.inl b, v⟩ κ) p := by
  refine ⟨⟨_,_,rfl,by intro h; cases h⟩,fun g D σ hg ht _ => ?_⟩
  obtain ⟨z,hz⟩ := hg.fits
  obtain ⟨E,_,he⟩ := hz.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at he
  obtain ⟨_,_,_,hb,hd⟩ := can E z D he
  obtain ⟨_,hs,_⟩ := can_base hz ht (hg.safe _ _ _ ht) hb hd
  refine ⟨⟨_,_,_,hs,hd⟩,fun _ _ _ hs _ => ?_⟩
  obtain ⟨E,z,r,w,h,_,hj,ha,hw,_,rfl⟩ := hs.base_inv ht
  rcases after E z _ r w h hj ha hw with hG | hc
  · exact .inl (hG _ (FMap.val_insert_self _ _ _))
  · exact .inr ⟨t,_,_,FMap.val_insert_self _ _ _,hc⟩

end SSA.FairPools.CSL.Proofs
