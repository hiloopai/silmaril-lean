module

public import Silmaril.Proofs.SSA.MorphismCompleteness.CellPrefix

/-!
# Comparing private allocations before arbitrary continuations

New proofs for Neel Krishnaswami's sequential heap equations.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap.Proofs

open _root_.SSA Nom SepAlg Ref Std HeapTypicality Machine
open HeapTypicality.Reserved (encode decode cell implementation)
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N]

local notation "J" => Implementation.model (implementation N)
local notation "K" => implementation N
local notation "C" => reserved N

variable {Γ : Ctx sig} {k : sig.LTy} {w : Heap N}

/-- Compare singleton prefixes at representatives with the same private
names. The intermediate states and even the result sorts may differ. -/
private theorem compare {X Y Z : Type} [Nominal N X] [Nominal N Y] [Nominal N Z]
    {p : (J).T X} {q : (J).T Y} {r : X → (J).T Z} {s : Y → (J).T Z}
    {x : X} {y : Y} {u t : Heap N} {B D : Finset N}
    (hp : Supports (↑D : Set N) p) (hq : Supports (↑D : Set N) q)
    (hr : FunSupports (↑D : Set N) r) (hs : FunSupports (↑D : Set N) s)
    (ep : (J).M.OutIs p w {Res.mk B (x, u)}) (eq : (J).M.OutIs q w {Res.mk B (y, t)})
    (fresh : Disjoint B D) (e : (J).M.out (r x) u = (J).M.out (s y) t) :
    (J).M.out (p.bind r) w = (J).M.out (q.bind s) w := by
  obtain ⟨pf, px, pd⟩ := bind_uniq equiv invent hp hr ep.1 ep.2.1
    ((ep.2.2 _).mpr rfl) (fun o h => (ep.2.2 o).mp h) fresh
  obtain ⟨qf, qx, qd⟩ := bind_uniq equiv invent hq hs eq.1 eq.2.1
    ((eq.2.2 _).mpr rfl) (fun o h => (eq.2.2 o).mp h) fresh
  obtain ⟨ef, es⟩ := out_eq_iff'.mp e
  refine out_eq_iff'.mpr ⟨pf.trans (ef.trans qf.symm), fun hn => ?_⟩
  obtain ⟨ex, ed⟩ := es (mt pf.mpr hn)
  exact ⟨fun o => by simp only [px, qx, ex], pd.trans (ed.trans qd.symm)⟩

variable (v : Tm sig .pure Γ (.base .val)) (γ : (implementation N).model.env Γ)

private theorem allocIs {l : N} (hw : l ∉ supp w) (hγ : l ∉ supp γ) :
    (J).M.OutIs ((J).act SEOp.alloc ((J).val v γ)) w
      {Res.mk {l} (l, w.set l (encode ((J).val v γ)))} := by
  let b := encode ((J).val v γ)
  have hb : l ∉ supp b := by
    rw [show supp (𝔸 := N) b = supp ((J).val v γ) from support _]
    exact fun e => hγ (supp_val v γ e)
  apply outIs_op
  change (mach N).step ⟨SEOp.alloc, b⟩ w = _
  rw [Std.step_alloc]
  congr 1
  ext o
  constructor
  · rintro ⟨x, h, h', rfl⟩
    exact alloc_outcome_eq b w h h' hw hb
  · rintro rfl
    exact ⟨l, hw, hb, rfl⟩

private theorem chooseName (w : Heap N) :
    ∃ l : N, l ∉ supp w ∧ l ∉ supp γ := by
  obtain ⟨l, h⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) w ∪ supp γ)
  exact ⟨l, by simpa only [Finset.mem_union, not_or] using h⟩

theorem allocWrite (v' : Tm sig .pure Γ (.base .val)) (r : RTm J (.base .loc :: Γ) k .reg) :
    (J).M.out ((RTm.op SEOp.alloc v (.op SEOp.write (.pair (.var .z) v'.wk) r.wk)).den γ) w =
      (J).M.out ((RTm.op SEOp.alloc v' r).den γ) w := by
  obtain ⟨a, hw, ha⟩ := chooseName γ w
  let t : RTm J (.base .loc :: Γ) k .reg := .op SEOp.write (.pair (.var .z) v'.wk) r.wk
  refine compare (supports_act (f := SEOp.alloc) v γ) (supports_act (f := SEOp.alloc) v' γ)
    ((RTm.lam t).funSupports_den γ) ((RTm.lam r).funSupports_den γ)
    (allocIs v γ hw ha) (allocIs v' γ hw ha) (Finset.disjoint_singleton_left.mpr ha) ?_
  change (J).M.out (t.den (γ, a)) _ = (J).M.out (r.den (γ, a)) _
  unfold t
  rw [writeOut, Ref.val_var_z, val_wk', RTm.den_wk, set_set]
  rw [Ref.val_var_z, Heap.set_dom]
  exact Finset.mem_insert_self _ _

theorem allocFree (r : RTm J Γ k .reg) :
    (J).M.out ((RTm.op SEOp.alloc v (.op SEOp.free (.var .z) r.wk.wk)).den γ) w =
      (J).M.out (r.den γ) w := by
  obtain ⟨a, hw, ha⟩ := chooseName γ w
  let t : RTm J (.base .loc :: Γ) k .reg := .op SEOp.free (.var .z) r.wk.wk
  have he : Res.mk (∅ : Finset N) (PUnit.unit, w) = Res.mk {a} (PUnit.unit, w) := by
    apply Res.mk_congr
    rw [supp_prod, supp_punit, Finset.empty_union]
    intro b hb
    have h : b ≠ a := fun e => hw (e ▸ hb)
    simp [h]
  have idle : (J).M.OutIs (Tree.ret PUnit.unit) w {Res.mk {a} (PUnit.unit, w)} := by
    rw [← he]
    exact outIs_ret _ _
  refine (compare (s := fun _ : PUnit => r.den γ) (supports_act (f := SEOp.alloc) v γ)
    (supports_ret_of_supp (by simp [supp_punit])) ((RTm.lam t).funSupports_den γ)
    (fun π hp _ => r.supports_den γ π hp) (allocIs v γ hw ha) idle
    (Finset.disjoint_singleton_left.mpr ha) ?_).trans (by rw [Tree.ret_bind])
  change (J).M.out (t.den (γ, a)) _ = (J).M.out (r.den γ) w
  unfold t
  rw [freeOut, Ref.val_var_z, RTm.den_wk, RTm.den_wk, Heap.erase_set (fun h => hw (Heap.dom_subset_supp w h))]
  rw [Ref.val_var_z, Heap.set_dom]
  exact Finset.mem_insert_self _ _

theorem allocNew (r : RTm J (.base .loc :: Γ) k .reg) :
    (J).M.out ((RTm.op SEOp.alloc v r).den γ) w =
      (J).M.out ((RTm.new (.inhale .unit (point K C (.var .z) v.wk).wk r.wk)).den γ) w := by
  obtain ⟨a, hw, ha⟩ := chooseName γ w
  let t : RTm J (.base .loc :: Γ) k .reg := .inhale .unit (point K C (.var .z) v.wk).wk r.wk
  have hn : (J).M.OutIs (J).new w {Res.mk {a} (a, w)} :=
    outIs_op (congrArg some (newSet_eq hw))
  refine compare (supports_act (f := SEOp.alloc) v γ) (supports_new _) ((RTm.lam r).funSupports_den γ)
    ((RTm.lam t).funSupports_den γ) (allocIs v γ hw ha) hn (Finset.disjoint_singleton_left.mpr ha) ?_
  change (J).M.out (r.den (γ, a)) _ = (J).M.out (t.den (γ, a)) w
  have fam : ((point K C (.var .z) (v.wk (B := (.base SBase.loc : sig.Ty)))).wk (A := .unit)).fam
      (γ, a) = ptF a (encode ((J).val v γ)) := by
    ext u h
    change h = Reserved.cell ((J).val (.var .z) ((γ, a) : (J).env (.base .loc :: Γ)))
      ((J).val v.wk ((γ, a) : (J).env (.base .loc :: Γ))) ↔ _
    rw [val_wk', Ref.val_var_z]
    rfl
  unfold t
  rw [RTm.den, fam]
  symm
  refine (refillOut a _ (fun h => hw (Heap.dom_subset_supp w h))
    ((RTm.lam (r.wk (A := .unit))).funSupports_den (γ, a))).trans ?_
  change (J).M.out ((r.wk (A := .unit)).den ((γ, a), .unit)) _ = _
  rw [RTm.den_wk]

end Silmaril.SSA.MorphismCompleteness.CellRules.ReservedHeap.Proofs
