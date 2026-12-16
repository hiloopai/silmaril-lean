module

public import Silmaril.SSA.TypedCompleteness.Chains.Defs
public import Silmaril.SSA.AllocationFreshness.Step.Thms

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Chains.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

variable {l : sig.LTy} {r : RTm (model N) Γ l .reg}

theorem allocStep (v : Tm sig .pure Γ (.base .val))
    (r : RTm (model N) (.base .loc :: Γ) l .reg) (γ : (model N).env Γ) (w : Heap N) (x : N)
    (hw : x ∉ supp w) (hg : x ∉ supp γ) :
    (model N).M.Step ((RTm.op SEOp.alloc v r).den γ) w {x} (r.den (γ, x))
      (w.set x ((model N).val v γ)) := by
  let q := w.set x ((model N).val v γ)
  have sub : {x} ⊆ supp (𝔸 := N) (x, q) := by
    rw [supp_prod, supp_name]
    exact Finset.subset_union_left
  exact
    ⟨⟨.inl SEOp.alloc, (model N).val v γ⟩, _, _, x, AllocationFreshness.alloc_node v r γ,
      step_alloc _ _, ⟨x, hw, fun h => hg (supp_val v γ h), rfl⟩, sub,
      ⟨_, (RTm.op SEOp.alloc v r).supports_den γ, Finset.disjoint_singleton_left.mpr hg⟩,
      Finset.disjoint_singleton_left.mpr hw, rfl⟩

/-- A successful run never shrinks the domain and at an allocation
head can be chosen to grow it strictly. -/
private theorem growth (hc : Chain r) (γ : (model N).env Γ) (w : Heap N) :
    ∃ B a u, (model N).M.Exits (r.den γ) w B a u ∧ w.dom.card ≤ u.dom.card ∧
      (∀ v s, r = .op .alloc v s → w.dom.card < u.dom.card) := by
  induction hc generalizing w with
  | ret v => exact ⟨∅, _, _, .ret _ _, le_rfl, fun _ _ he => by cases he⟩
  | @alloc Γ l v r _ ih =>
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (supp w ∪ supp γ : Finset N)
    have hw : x ∉ supp w := fun h => hx (Finset.mem_union_left _ h)
    have hg : x ∉ supp γ := fun h => hx (Finset.mem_union_right _ h)
    let q := w.set x ((model N).val v γ)
    have st := allocStep v r γ w x hw hg
    obtain ⟨B, a, u, ha, hq, _⟩ := ih (γ, x) q
    have hs : w.dom.card < q.dom.card := by
      rw [show q.dom = insert x w.dom from Heap.set_dom ..,
        Finset.card_insert_of_notMem (fun h => hw (Heap.dom_subset_supp w h))]
      exact Nat.lt_succ_self _
    exact ⟨_, a, u, .step st ha, hs.le.trans hq, fun _ _ _ => hs.trans_le hq⟩

theorem growth_not_ro (v : Tm sig .pure Γ (.base .val))
    {s : RTm (model N) (.base .loc :: Γ) l .reg} (hc : Chain s) (γ : (model N).env Γ) (w : Heap N) :
    ¬ (model N).M.RoOut ((RTm.op SEOp.alloc v s).den γ) w := by
  obtain ⟨B, a, u, he, _, h⟩ := growth (.alloc v hc) γ w
  have hg := h v s rfl
  have ho : (model N).M.ExitsTo ((RTm.op SEOp.alloc v s).den γ) w (Res.mk B (a, u)) :=
    ⟨_, _, _, he, rfl⟩
  rintro ⟨_, ⟨_, hn⟩ | ⟨_, _, _, hh⟩⟩
  · exact hn _ ho
  obtain ⟨π, e, _⟩ := Res.mk_eq_mk.mp (hh _ ho)
  have eg : π • u = w := congrArg Prod.snd e
  rw [← eg, Heap.smul_dom, Finset.card_map] at hg
  exact lt_irrefl _ hg

end SSA.TypedCompleteness.Chains.Proofs
