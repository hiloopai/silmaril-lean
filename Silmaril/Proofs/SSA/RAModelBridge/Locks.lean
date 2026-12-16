module

public import Silmaril.Proofs.SSA.RAModelBridge.Stores
public import Silmaril.Proofs.SSA.RAModelBridge.Soundness

public section

/-! Relate the lock table of the calculus to Krishnaswami's view-lock invariant. -/
namespace SSA.RAModelBridge.Proofs
open Nom SepAlg
open scoped Pointwise ProdAlg
noncomputable section
variable {A X : Type} [DecidableEq A] {m : Memory A} {h g : Heap A} {o : Owner A} {a : A}

theorem part_sc (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m o h) (ha : a ∉ h.dom) :
    RA.WF (m.partStore h a o) ∧ RA.SC (m.partStore h a o) a h.val := by
  have hw' : Memory.WF { m with heap := h } :=
    ⟨hw.last, fun x v hx => hw.value x v (Heap.join_val hj hx), hw.owner, hw.message⟩
  refine ⟨pack_wf hw' _, m.view o, by simp [Memory.partStore, Memory.pack, ha],
    Heap.val_eq_none ha, ?_⟩
  intro x hx
  by_cases he : x ∈ h.dom
  · obtain ⟨v, hval⟩ := Option.ne_none_iff_exists'.mp ((h.hdom x).mp he)
    obtain ⟨U, hu⟩ := hw.value x v (Heap.join_val hj hval)
    have hts := le_antisymm (fits_le hw (hw.owner o) x) (hv x he)
    refine .inr ⟨v, m.log x, U, hval, by simp [Memory.partStore, Memory.pack, he], ?_, ?_⟩
    · rw [hts]; exact hw.last x
    · rwa [hts]
  · exact .inl ⟨Heap.val_eq_none he, by simp [Memory.partStore, Memory.pack, he, hx]⟩

variable [Infinite A] [Nominal A X] {c d : Config A X} {root ℓ : A} {B : Finset A}

theorem free_lock (hc : Certified root c) (hr : Run root c B d)
    (hl : d.pool.lk.val ℓ = some .free) :
    ∃ (R : Std.Fml A) (p : Part A (Heap A) (Std.Fml A)) (g : Heap A),
      p ∈ (Std.thr A).sem R ∧ Join p.1 g d.mem.heap ∧ Sees d.mem (.inr ℓ) p.1 ∧
        ∀ a ∉ p.1.dom, RA.WF (d.mem.partStore p.1 a (.inr ℓ)) ∧
          RA.SC (d.mem.partStore p.1 a (.inr ℓ)) a p.1.val := by
  obtain ⟨hw, _, _, _, hrel, hv, _⟩ := run_certified hc hr
  obtain ⟨R, p, he⟩ := hrel.corr.lk_free hl
  obtain ⟨_, hf⟩ := hrel.whole
  have hsee := hv (.lock ℓ) _ rfl
  obtain ⟨g, _, hj⟩ := hf.prod.take (Pool.Cfg.lock_mem_slots.mpr (FMap.mem_dom_of_eq_some he))
  rw [Pool.Cfg.part_lock_of he] at hj hsee
  exact ⟨R, p, g.1, hf.good.free _ _ _ he, hj.1, hsee, fun _ ha => part_sc hw hj.1 hsee ha⟩

theorem points_to_lock {p : Part A (Heap A) (Std.Fml A)} {x : A} {n : ℕ}
    (hp : p ∈ (Std.thr A).sem ⟨.ptAny x, n⟩) (hw : m.WF)
    (hj : Join p.1 g m.heap) (hs : Sees m (.inr ℓ) p.1) (ha : a ∉ p.1.dom) :
    ∃ w : RA.WStore A (Val A), w.1 = m.partStore p.1 a (.inr ℓ) ∧
      w ∈ (RA.viewLock (El := fun _ : Unit => Unit) (RA.cellInv x) a () ()).sat () := by
  obtain ⟨hw', hsc⟩ := part_sc hw hj hs ha
  refine ⟨⟨_, hw'⟩, rfl, rfl, p.1.val, ?_, hsc⟩
  obtain ⟨v, rfl⟩ := hp
  intro y
  change (Heap.single x v).val y ≠ none ↔ y = x
  rw [← Heap.hdom, Heap.single_dom, Finset.mem_singleton]

end
end SSA.RAModelBridge.Proofs
