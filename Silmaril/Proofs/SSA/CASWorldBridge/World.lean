module

public import Silmaril.SSA.CASWorldBridge.Defs
import Silmaril.Proofs.SSA.CASWorldBridge.Threads
import Silmaril.Proofs.SSA.CASWorldBridge.Product

public section
namespace SSA.CASWorldBridge.Proofs

open Nom SepAlg RAV Pool
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W B F X : Type} [NomSepAlg A W] [NomSepAlg A B] [Nominal A F] [Nominal A X]
  {M : Machine A S W} {R : Over M B}
  {sem : F → Set (Part A W F)} {t : A} {g : Part A W F} {D E : Finset A}
  {s : St A S X} {V : Views A} {m : B} {σ : Cfg A S W F X} {τ : Tok A F}
variable {p : WSlot A → Part A B F} {f : F}
  {Q : Set (X × Part A W F)} {Sp : Set (Part A W F)}

private theorem forward (h : RInv R sem t g D (s, V) m σ) (hf : FitsAt sem σ g (R.erase m, τ))
    (hp : Decomposition R t g s σ (m, τ) p) (hm : MainPost M sem Q Sp t D σ)
    (hd : Detached sem f s σ) (hD : D ⊆ E) (hV : supp V ⊆ E) (hz : supp (m, τ) ⊆ E) :
    World R sem Q Sp (p .env) E s V m (data t σ f p) (m, τ) := by
  have hc := h.rel.corr
  refine ⟨hp.prod.congr (fun j _ => by cases j <;> rfl), rfl, trivial,
    fun _ _ e => (thread h hf hp hm hd hD hV e).1, ?_, ?_, ?_, ?_, ?_, hc.thrD.trans hD, hz, hV⟩
  · intro i hi
    obtain ⟨_, e⟩ := St.mem_threads.mp hi
    exact (thread h hf hp hm hd hD hV e).2
  · intro a
    have e := hf.agree.hdls a
    by_cases ha : s.mode a = some ThrMode.joinable
    · obtain ⟨⟨q, st⟩, ht⟩ := FMap.mem_dom_iff.mp ((hc.th a).1 ha)
      simpa [ha, data, ht] using e
    · have ht := FMap.val_eq_none (mt (hc.th a).2 ha)
      simpa [ha, ht] using e
  · intro l
    have e := hf.agree.cells l
    have hl : s.lk.val l = _ := hc.lk l
    rw [hl]
    cases el : σ.lk.val l with
    | none => simpa [el] using e
    | some ent =>
      obtain ⟨q, st⟩ := ent
      cases st <;> simpa [data, el, LockE.st, LockSt.heldB, LockE.isHeld] using e
  · intro l hl
    have hj := lock_mem_wslots.mpr (FMap.mem_dom_of_eq_some hl)
    have ep := hp.slot _ hj (by simp)
    have he := (hc.lk l).symm.trans hl
    obtain ⟨⟨q, st⟩, e, es⟩ := Option.map_eq_some_iff.mp he
    cases st with
    | held => cases es
    | free r =>
      rw [source, Cfg.part_lock_of e] at ep
      change R.eraseP (p (.lock l)) = r at ep
      simp only [data, e, Option.map_some, Option.getD_some]
      exact ⟨ep.symm ▸ hf.good.free _ _ _ e, current hp hj ep (h.cur.lock _ _ _ e)⟩
  · intro l hl
    have hj := lock_mem_wslots.mpr (FMap.mem_dom_of_eq_some hl)
    have ep := hp.slot _ hj (by simp)
    obtain ⟨⟨q, st⟩, e, es⟩ := Option.map_eq_some_iff.mp ((hc.lk l).symm.trans hl)
    cases st with
    | free _ => cases es
    | held =>
      rw [source, Cfg.part_lock_of e] at ep
      exact R.eq_emp_of_eraseP ep

theorem world_iff (h : RInv R sem t g D (s, V) m σ) (hf : FitsAt sem σ g (R.erase m, τ))
    (hp : Decomposition R t g s σ (m, τ) p) (hm : MainPost M sem Q Sp t D σ) (hD : D ⊆ E) :
    World R sem Q Sp (p .env) E s V m (data t σ f p) (m, τ) ↔
      supp V ⊆ E ∧ supp (m, τ) ⊆ E ∧ Detached sem f s σ := by
  refine ⟨fun hw => ⟨hw.vD, hw.zD, ?_⟩, fun ⟨hv, hz, hd⟩ => forward h hf hp hm hd hD hv hz⟩
  intro a ha hn he
  have hi := St.inl_mem_threads.mpr ha
  have ho : a ∉ σ.out.dom := fun hout => h.rel.corr.fresh (h.rel.corr.out a hout ▸ ha)
  have hs := rSafeX_none_iff.mp (hw.safe (.inl a) hi)
  have ct : (data t σ f p).ct (.inl a) = Machine.stopTree A F S X := by
    simp [data, tid, FMap.val_eq_none hn, FMap.val_eq_none ho]
  have got := hs.unfold.stop _ ct
  change p (.thr (.inl a)) ∈ R.semUp sem ((data t σ f p).qf a) (V.view (.inl a)) at got
  rw [empty_part hp hi hn he] at got
  simpa [data, FMap.val_eq_none he, hn, R.eraseP_emp] using got.1

theorem main_univ (h : RInv R sem t g D (s, V) m σ) :
    MainPost M sem Set.univ Set.univ t D σ := by
  refine ⟨fun c q e => ?_, fun _ _ _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _⟩
  exact (h.rel.safe t c q e).weaken (Finset.Subset.refl _)
    (fun _ _ _ => Set.subset_univ _) (fun _ _ _ => Set.subset_univ _)

theorem good (h : RInv R sem t g D (s, V) m σ) (hm : MainPost M sem Q Sp t D σ)
    (hd : Detached sem f s σ) :
    ∃ τ p, FitsAt sem σ g (R.erase m, τ) ∧ Decomposition R t g s σ (m, τ) p ∧
      World R sem Q Sp (p .env) (D ∪ supp V ∪ supp (m, τ)) s V m (data t σ f p) (m, τ) := by
  obtain ⟨τ, hf⟩ := h.rel.whole
  obtain ⟨p, hp⟩ := decompose h.rel.corr hf
  exact ⟨τ, p, hf, hp, forward h hf hp hm hd (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right⟩

theorem not_faults (h : RInv R sem t g D (s, V) m σ) (hd : Detached sem f s σ) :
    ¬ RPoolFaults R.MR (s, V) m := by
  obtain ⟨_, _, _, _, hw⟩ := good h (main_univ h) hd
  exact RAV.Good.not_faults R.equivariant R.w1
    (fun _ _ _ => Set.Subset.rfl) (fun _ _ _ => Set.Subset.rfl) hw

end SSA.CASWorldBridge.Proofs
