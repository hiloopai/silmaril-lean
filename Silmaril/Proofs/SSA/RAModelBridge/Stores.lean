module

public import Silmaril.Proofs.SSA.RAModelBridge.Memory

public section

/-! Correspondence with Neel Krishnaswami's actual two-cell RA machine. -/
namespace SSA.RAModelBridge.Proofs
open Nom SepAlg RA
open scoped Pointwise ProdAlg
noncomputable section
variable {A : Type} [DecidableEq A] {m : Memory A} {k : FMap A (Owner A)}
  {t τ x y : A} {o : Owner A} {v : Val A}

omit [DecidableEq A] in
private theorem address (hl : m.Layout k) (ht : k.val τ = some o) : τ ∉ m.heap.dom :=
  Finset.disjoint_left.mp hl.separate (FMap.mem_dom_of_eq_some ht)

private theorem pack_view (hl : m.Layout k) (ht : k.val τ = some o) :
    (m.pack k).val τ = some (.view (m.view o)) := by simp [Memory.pack, address hl ht, ht]

private theorem pack_hist (hx : x ∈ m.heap.dom) : (m.pack k).val x = some (.hist (m.log x)) := by
  simp [Memory.pack, hx]

private theorem hist_live {H} (e : (m.pack k).val x = some (.hist H)) :
    x ∈ m.heap.dom ∧ H = m.log x := by
  by_cases hx : x ∈ m.heap.dom
  · exact ⟨hx, Cell.hist.inj (Option.some.inj (e.symm.trans (pack_hist hx)))⟩
  · simp only [Memory.pack, ite_eq_right hx] at e
    cases he : k.val x <;> rw [he] at e <;> cases e

theorem pack_wf (hw : m.WF) (k : FMap A (Owner A)) : RA.WF (m.pack k) := by
  intro a c V ea hv x H ex
  obtain ⟨_, rfl⟩ := hist_live ex
  by_cases h : a ∈ m.heap.dom
  · rw [pack_hist h] at ea
    obtain rfl := Option.some.inj ea
    obtain ⟨n, v, e⟩ := hv
    exact hw.message _ _ _ _ e x
  · simp only [Memory.pack, ite_eq_right h] at ea
    cases he : k.val a with
    | none => rw [he] at ea; cases ea
    | some o =>
      rw [he, Option.map_some] at ea
      obtain rfl := Option.some.inj ea
      change V = m.view o at hv
      rw [hv]
      exact hw.owner o x

private theorem install_pack (hl : m.Layout k) (ht : k.val τ = some o) (V : View A) :
    (m.install o V).pack k = (m.pack k).put τ (some (.view V)) := by
  apply Store.ext_val
  funext y
  by_cases e : y = τ
  · subst y
    simp [Memory.pack, Memory.install, address hl ht, ht]
  · rw [Store.put_val_ne _ _ e]
    simp only [Memory.pack, Memory.install]
    cases h : k.val y with
    | none => rfl
    | some p =>
      have ne : p ≠ o := fun hp => e (hl.unique (hp ▸ h) ht)
      simp [ne]

private theorem put_back (w : Store A (Val A)) (x : A) : w.put x (w.val x) = w := by
  apply Store.ext_val
  funext y
  by_cases h : y = x
  · subst y; exact Store.put_val_self _ _ _
  · exact Store.put_val_ne _ _ h

private theorem write_pack (hl : m.Layout k) (ht : k.val τ = some (.inl t))
    (hx : x ∈ m.heap.dom) (n : ℕ) :
    (m.write t x v n).pack k =
      ((m.pack k).put x (some (.hist ((m.log x).add n (v, (m.view (.inl t)).set x n))))).put
        τ (some (.view ((m.view (.inl t)).set x n))) := by
  have hd : (m.write t x v n).heap.dom = m.heap.dom := by
    by_cases h : m.clock.ts x < n <;> simp [Memory.write, h, hx]
  have ne : x ≠ τ := fun e => address hl ht (e ▸ hx)
  apply Store.ext_val
  funext y
  by_cases hy : y = x
  · subst y
    rw [pack_hist (hd.symm ▸ hx), Store.put_val_ne _ _ ne, Store.put_val_self]
    simp [Memory.write]
  have eq : ((m.write t x v n).pack k).val y =
      ((m.install (.inl t) ((m.view (.inl t)).set x n)).pack k).val y := by
    simp only [Memory.pack, hd]
    by_cases hy' : y ∈ m.heap.dom <;> simp [Memory.write, Memory.install, hy, hy']
  rw [eq, install_pack hl ht]
  by_cases h : y = τ
  · subst y; simp
  · rw [Store.put_val_ne _ _ h, Store.put_val_ne _ _ h, Store.put_val_ne _ _ hy]

theorem free_pack (hl : m.Layout k) (hx : x ∈ m.heap.dom) :
    (m.free x).pack k = (m.pack k).put x none := by
  have he := FMap.not_mem_dom_iff.mp (Finset.disjoint_right.mp hl.separate hx)
  apply Store.ext_val
  funext y
  by_cases e : y = x
  · subst y; simp [Memory.pack, Memory.free, he]
  · rw [Store.put_val_ne _ _ e]; simp [Memory.pack, Memory.free, e]

variable [Infinite A]

theorem raW_step_iff {a : (raSig A (Val A)).Act} {w w' : WStore A (Val A)} {B b} :
    (raW A (Val A)).ActStep a w B b w' ↔ (raMachine A (Val A)).ActStep a w.1 B b w'.1 := by
  unfold Machine.ActStep
  rw [(wfInv A (Val A)).supp_pair, (wfInv A (Val A)).supp_val]
  constructor
  · rintro ⟨_, he, h, hB, hd⟩
    obtain ⟨O, e, rfl⟩ := Machine.sub_step_eq he
    exact ⟨O, e, Machine.mem_subSet.mp h, hB, hd⟩
  · rintro ⟨O, he, h, hB, hd⟩
    exact ⟨_, Machine.sub_step_some he, Machine.mem_subSet.mpr h, hB, hd⟩

private theorem out_step {a : (raSig A (Val A)).Act} {w w' : Store A (Val A)} {B b}
    {F : Upd A (Val A) ((raSig A (Val A)).Ret a.kind)}
    (he : (raMachine A (Val A)).step a w = relStep (Out τ x F) w) :
    (raMachine A (Val A)).ActStep a w B b w' ↔ B = ∅ ∧ Out τ x F w b w' := by
  constructor
  · rintro ⟨O, e, h, hB, _⟩
    exact relStep_mem (he.symm.trans e) h hB
  · rintro ⟨rfl, hr⟩
    exact ⟨_, he.trans (relStep_some ⟨b, w', hr⟩), ⟨_, _, hr, rfl⟩,
      Finset.empty_subset _, Finset.disjoint_empty_left _⟩

theorem read_exact (hl : m.Layout k) (ht : k.val τ = some (.inl t)) {B b w'} :
    (raMachine A (Val A)).ActStep ⟨.read, (τ, x)⟩ (m.pack k) B b w' ↔
      ∃ m', Access m t (Std.readA x) B b m' ∧ w' = m'.pack k := by
  rw [out_step (RA.step_read _ _ _)]
  constructor
  · rintro ⟨rfl, _, _, _, _, _, e₁, e₂, ⟨V, H, n, U, rfl, rfl, hn, he, rfl, rfl⟩, rfl⟩
    obtain rfl : V = m.view (.inl t) := Cell.view.inj (Option.some.inj (e₁.symm.trans (pack_view hl ht)))
    obtain ⟨hx, rfl⟩ := hist_live e₂
    refine ⟨_, .read hx hn he, ?_⟩
    rw [install_pack hl ht, ← e₂, put_back]
  · rintro ⟨m', ha, rfl⟩
    cases ha with
    | @read _ n _ U hx hn he =>
      refine ⟨rfl, fun e => address hl ht (e.symm ▸ hx), _, _, _, _, pack_view hl ht, pack_hist hx,
        ⟨_, _, n, U, rfl, rfl, hn, he, rfl, rfl⟩, ?_⟩
      rw [install_pack hl ht, ← pack_hist (k := k) hx, put_back]

theorem write_exact (hl : m.Layout k) (ht : k.val τ = some (.inl t)) {B w'} :
    (raMachine A (Val A)).ActStep ⟨.write, (τ, x, v)⟩ (m.pack k) B () w' ↔
      ∃ m', Access m t (Std.writeA x v) B PUnit.unit m' ∧ w' = m'.pack k := by
  rw [out_step (RA.step_write _ _ _ _)]
  constructor
  · rintro ⟨rfl, _, _, _, _, _, e₁, e₂, ⟨V, H, n, rfl, rfl, hn, he, rfl, rfl⟩, rfl⟩
    obtain rfl : V = m.view (.inl t) := Cell.view.inj (Option.some.inj (e₁.symm.trans (pack_view hl ht)))
    obtain ⟨hx, rfl⟩ := hist_live e₂
    exact ⟨_, .write hx hn he, (write_pack hl ht hx n).symm⟩
  · rintro ⟨m', ha, rfl⟩
    cases ha with
    | @write _ n _ hx hn he =>
      exact ⟨rfl, fun e => address hl ht (e.symm ▸ hx), _, _, _, _, pack_view hl ht, pack_hist hx,
        ⟨_, _, n, rfl, rfl, hn, he, rfl, rfl⟩, write_pack hl ht hx n⟩

theorem read_fault (hw : m.WF) (hl : m.Layout k) (ht : k.val τ = some (.inl t)) :
    (raMachine A (Val A)).step ⟨.read, (τ, x)⟩ (m.pack k) = none ↔ x ∉ m.heap.dom := by
  constructor
  · intro he hx
    exact RA.read_ne_none_of_wf (pack_wf hw k) (pack_view hl ht) (pack_hist hx) he
  · intro hn
    by_contra e
    obtain ⟨_, _, _, _, _, he, _⟩ := RA.read_ne_none_iff.mp e
    exact hn (hist_live he).1

theorem write_fault (hl : m.Layout k) (ht : k.val τ = some (.inl t)) :
    (raMachine A (Val A)).step ⟨.write, (τ, x, v)⟩ (m.pack k) = none ↔ x ∉ m.heap.dom := by
  constructor
  · intro he hx
    exact RA.write_ne_none_iff.mpr ⟨_, _, pack_view hl ht, pack_hist hx⟩ he
  · intro hn
    by_contra e
    obtain ⟨_, _, _, he⟩ := RA.write_ne_none_iff.mp e
    exact hn (hist_live he).1

-- The view cells for threads and free locks share the representation.
theorem publish_fork (hl : m.Layout k) (ht : k.val τ = some (.inl t))
    (hx : x ∉ supp (m.pack k)) (ho : ∀ y, k.val y ≠ some o) :
    (m.publish t o).Layout (k.insert x o) ∧
    (raMachine A (Val A)).ActStep ⟨.fork, τ⟩ (m.pack k) {x} x
      ((m.publish t o).pack (k.insert x o)) := by
  have hd : x ∉ m.heap.dom := fun h => hx (Store.mem_supp_of_val (pack_hist h))
  have layout : (m.publish t o).Layout (k.insert x o) := by
    refine ⟨?_, fun {a b u} ha hb => ?_⟩
    · change Disjoint (insert x k.dom) m.heap.dom
      exact Finset.disjoint_insert_left.mpr ⟨hd, hl.separate⟩
    by_cases h : a = x <;> by_cases e : b = x
    · exact h.trans e.symm
    · rw [h, FMap.val_insert_self] at ha
      rw [FMap.val_insert_of_ne _ e] at hb
      exact (ho b (hb.trans ha.symm)).elim
    · rw [e, FMap.val_insert_self] at hb
      rw [FMap.val_insert_of_ne _ h] at ha
      exact (ho a (ha.trans hb.symm)).elim
    · rw [FMap.val_insert_of_ne _ h] at ha
      rw [FMap.val_insert_of_ne _ e] at hb
      exact hl.unique ha hb
  have he : (m.publish t o).pack (k.insert x o) = (m.pack k).put x (some (.view (m.view (.inl t)))) := by
    apply Store.ext_val
    funext y
    by_cases e : y = x
    · subst y; simp [Memory.pack, Memory.publish, Memory.install, hd]
    · rw [Store.put_val_ne _ _ e]
      simp only [Memory.pack, Memory.publish, Memory.install, FMap.val_insert_of_ne _ e]
      cases h : k.val y with
      | none => rfl
      | some p =>
        have ne : p ≠ o := fun h' => ho y (h' ▸ h)
        simp [ne]
  rw [he]
  exact ⟨layout, _, (RA.step_fork _ _).trans (newStep_some (pack_view hl ht) rfl),
    ⟨x, hx, Finset.notMem_empty _, rfl⟩, singleton_subset_supp_pair _ _,
    Finset.disjoint_singleton_left.mpr hx⟩

theorem collect_join (hl : m.Layout k) (ht : k.val τ = some (.inl t))
    (hx : k.val x = some o) (hne : τ ≠ x) :
    (m.collect t o).Layout (k.erase x) ∧
    (raMachine A (Val A)).ActStep ⟨.join, (τ, x)⟩ (m.pack k) ∅ ()
      ((m.collect t o).pack (k.erase x)) := by
  have layout : m.Layout (k.erase x) := by
    refine ⟨hl.separate.mono_left (Finset.erase_subset _ _), fun {a b u} ha hb => ?_⟩
    have ha' : a ≠ x := Finset.ne_of_mem_erase (FMap.mem_dom_of_eq_some ha)
    have hb' : b ≠ x := Finset.ne_of_mem_erase (FMap.mem_dom_of_eq_some hb)
    rw [FMap.val_erase_of_ne _ ha'] at ha
    rw [FMap.val_erase_of_ne _ hb'] at hb
    exact hl.unique ha hb
  have he : m.pack (k.erase x) = (m.pack k).put x none := by
    apply Store.ext_val
    funext y
    by_cases h : y = x
    · subst y; simp [Memory.pack, address hl hx]
    · rw [Store.put_val_ne _ _ h]; simp [Memory.pack, h]
  refine ⟨⟨layout.separate, layout.unique⟩, (out_step (RA.step_join _ _ _)).mpr ?_⟩
  refine ⟨rfl, hne, _, _, _, _, pack_view hl ht, pack_view hl hx, ⟨_, _, rfl, rfl, rfl, rfl⟩, ?_⟩
  rw [Memory.collect, install_pack layout ((FMap.val_erase_of_ne k hne).trans ht), he]

theorem alloc_pack (hl : m.Layout k) (ht : k.val τ = some (.inl t)) (hx : x ∉ supp (m.pack k))
    (hv : x ∉ supp v) :
    (m.alloc t x v).Layout k ∧
    (raMachine A (Val A)).ActStep ⟨.alloc, (τ, v)⟩ (m.pack k) {x} x ((m.alloc t x v).pack k) := by
  have hk : x ∉ k.dom := by
    intro hx'
    obtain ⟨o, e⟩ := FMap.mem_dom_iff.mp hx'
    exact hx (Store.mem_supp_of_val (pack_view hl e))
  have he : (m.alloc t x v).pack k =
      (m.pack k).put x (some (.hist (Hist.empty.add 0 (v, m.view (.inl t))))) := by
    apply Store.ext_val
    funext y
    by_cases h : y = x
    · subst y; simp [Memory.pack, Memory.alloc]
    · rw [Store.put_val_ne _ _ h]; simp [Memory.pack, Memory.alloc, h]
  refine ⟨⟨Finset.disjoint_insert_right.mpr ⟨hk, hl.separate⟩, hl.unique⟩, ?_⟩
  rw [he]
  exact ⟨_, (RA.step_alloc _ _ _).trans (newStep_some (pack_view hl ht) rfl),
    ⟨x, hx, hv, rfl⟩, singleton_subset_supp_pair _ _, Finset.disjoint_singleton_left.mpr hx⟩

end
end SSA.RAModelBridge.Proofs
