module

public import Silmaril.Proofs.SSA.CASTimestampCollapse.History

/-! Simulating Neel Krishnaswami's RA pool with exactly the same private names. -/

public section
namespace SSA.CASTimestampCollapse.Proofs

open Nom RAV
variable {A : Type} {l : A} {k : ℕ} {v w : Views A} {V W : RA.View A}

private theorem get_le {x y : Option (RA.View A)} (h : Option.Rel (Saved l k) x y) :
    Saved l k (x.getD RA.View.zero) (y.getD RA.View.zero) := by
  cases h with
  | none => exact ⟨le_rfl, fun bad => (Nat.not_lt_zero _ bad).elim⟩
  | some p => exact p

theorem view_saved (p : Board l k v w) (i : Thr A) : Saved l k (v.view i) (w.view i) := by
  cases i with
  | inl a => exact get_le (p.thr a)
  | inr _ => exact p.main

variable [DecidableEq A] {f g : FMap A (RA.View A)}

private theorem put_map (p : ∀ a, Option.Rel (Saved l k) (f.val a) (g.val a))
    (q : Saved l k V W) (a b : A) : Option.Rel (Saved l k) ((f.insert a V).val b) ((g.insert a W).val b) := by
  by_cases eq : b = a
  · subst b
    rw [FMap.val_insert_self, FMap.val_insert_self]
    exact .some q
  · rw [FMap.val_insert_of_ne _ eq, FMap.val_insert_of_ne _ eq]
    exact p b

private theorem drop_map (p : ∀ a, Option.Rel (Saved l k) (f.val a) (g.val a))
    (a b : A) : Option.Rel (Saved l k) ((f.erase a).val b) ((g.erase a).val b) := by
  by_cases eq : b = a
  · subst b
    rw [FMap.val_erase_self, FMap.val_erase_self]
    exact .none
  · rw [FMap.val_erase_of_ne _ eq, FMap.val_erase_of_ne _ eq]
    exact p b

theorem put (p : Board l k v w) (i : Thr A) (q : Saved l k V W) :
    Board l k (v.setView i V) (w.setView i W) := by
  cases i with
  | inl a => exact ⟨p.main, put_map p.thr q a, p.lk⟩
  | inr _ => exact ⟨q, p.thr, p.lk⟩

theorem store (p : Board l k v w) (a : A) (q : Saved l k V W) :
    Board l k (v.setLock a V) (w.setLock a W) :=
  ⟨p.main, p.thr, put_map p.lk q a⟩

theorem collect (p : Board l k v w) (i : Thr A) (a : A) :
    Board l k ((v.setView i (v.view i ⊔ v.lock a)).dropLock a)
      ((w.setView i (w.view i ⊔ w.lock a)).dropLock a) := by
  have q := put p i (join_saved (view_saved p i) (get_le (p.lk a)))
  exact ⟨q.main, q.thr, drop_map q.lk a⟩

theorem collect_child (p : Board l k v w) (i : Thr A) (a : A) :
    Board l k ((v.setView i (v.view i ⊔ v.view (.inl a))).dropThr a)
      ((w.setView i (w.view i ⊔ w.view (.inl a))).dropThr a) := by
  have q := put p i (join_saved (view_saved p i) (view_saved p (.inl a)))
  exact ⟨q.main, drop_map q.thr a, q.lk⟩

variable [Infinite A]

private theorem history_supp {a : A} {h j : Hist A} (p : History l k a h j) :
    supp (𝔸 := A) h ⊆ supp j := by
  refine Nom.supp_subset fun π fix => Hist.ext_msg fun t => ?_
  rw [Hist.smul_msg]
  cases e : h.msg t with
  | none => rfl
  | some f =>
    obtain ⟨x, V⟩ := f
    obtain ⟨s, W, he, hv⟩ := p.cover _ _ _ e
    have sub : supp (𝔸 := A) (x, V) ⊆ supp (x, W) := by
      rw [supp_prod, supp_prod]
      exact Finset.union_subset_union Finset.Subset.rfl (RA.View.supp_subset_of_le hv)
    have eq : π • (x, V) = (x, V) :=
      smul_eq_of_fixes_supp fun b hb => fix b (Hist.supp_msg_subset he (sub hb))
    exact congrArg some eq

private theorem map_supp {Y : Type} [Nominal A Y] {f g : FMap A Y} {R : A → Y → Y → Prop}
    (p : ∀ a, Option.Rel (R a) (f.val a) (g.val a))
    (s : ∀ a x y, R a x y → supp (𝔸 := A) x ⊆ supp y) :
    supp (𝔸 := A) f ⊆ supp g := by
  have entry : ∀ a V, f.val a = some V → ∃ W, g.val a = some W ∧ R a V W := by
    intro a V e
    have q := p a
    rw [e] at q
    generalize g.val a = z at q ⊢
    cases q with | some h => exact ⟨_, rfl, h⟩
  intro x hx
  rcases FMap.mem_supp.mp hx with dom | ⟨a, V, e, hx⟩
  · obtain ⟨V, e⟩ := FMap.mem_dom_iff.mp dom
    obtain ⟨W, eq, _⟩ := entry x V e
    exact g.dom_subset_supp (FMap.mem_dom_of_eq_some eq)
  · obtain ⟨W, eq, hw⟩ := entry a V e
    exact FMap.supp_val_subset eq (s a V W hw hx)

theorem memory_supp {m n : Mem A} (p : Memory l k m n) : supp (𝔸 := A) m ⊆ supp n := by
  refine map_supp p fun _ c d h => ?_
  rw [Excl.supp_eq, Excl.supp_eq]
  exact history_supp h

theorem views_supp (p : Board l k v w) : supp (𝔸 := A) v ⊆ supp w := by
  have s : ∀ (_ : A) V W, Saved l k V W → supp (𝔸 := A) V ⊆ supp W :=
    fun _ _ _ h => RA.View.supp_subset_of_le h.le
  rw [Views.supp_eq, Views.supp_eq]
  exact Finset.union_subset_union (RA.View.supp_subset_of_le p.main.le)
    (Finset.union_subset_union (map_supp p.thr s) (map_supp p.lk s))

end SSA.CASTimestampCollapse.Proofs
