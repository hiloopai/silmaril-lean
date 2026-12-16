module

public import Silmaril.SSA.LocalDivergence.Relay.Bound.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Defs

/-!
# Preservation of relay certificate bounds in Neel Krishnaswami's pools

See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.Bound
open Nom Pool SepAlg
open scoped ProdAlg

variable {T T' : Tbl ℤ World Formula} {x y ℓ : ℤ} {n k : ℕ} {z : PartR}

private def limit (T : Tbl ℤ World Formula) (y x a : ℤ) : ℕ :=
  match T.lk.val a with
  | some (.credential (.inl b), _) => if a = y then b else 0
  | some (.sign y' x' k, _) => if y' = y ∧ x' = x then k + 1 else 0
  | _ => 0

theorem exists_bounded (h : ∀ e, T.lk.val y ≠ some (.credential (.inr x), e)) :
    ∃ n, Bounded T y x n := by
  refine ⟨T.lk.dom.sup (limit T y x), ?_, ?_⟩
  · intro c e k he hk
    cases c with
    | inl b =>
      exact lt_of_lt_of_le hk (Finset.le_sup_of_le (FMap.mem_dom_of_eq_some he)
        (by simp [limit, he]))
    | inr a =>
      change a = x at hk
      subst a
      exact (h e he).elim
  · intro ℓ k e he
    exact Nat.lt_of_succ_le (Finset.le_sup_of_le (FMap.mem_dom_of_eq_some he)
      (by simp [limit, he]))

theorem seal_lock {c : Credit} {i : ℕ} (ha : T.Agree z) (hc : Sub (sealPart y c i) z) :
    ∃ e, T.lk.val y = some (.credential c, e) := by
  obtain ⟨d, hd, _⟩ := cell_sub hc
  obtain ⟨⟨f, e⟩, he, heq⟩ := Option.map_eq_some_iff.mp ((ha.cells y).symm.trans hd)
  have hf : f = .credential c := (congrArg LCell.fml heq).trans (cell_sub_fml hc hd).1
  exact ⟨e, hf ▸ he⟩

theorem badge_lock (ha : T.Agree z) (hb : Sub (badge ℓ y x k) z) :
    T.lk.val ℓ = some (.sign y x k, .held) := by
  obtain ⟨⟨f, e⟩, he, heq⟩ :=
    Option.map_eq_some_iff.mp ((ha.cells ℓ).symm.trans (cell_full_sub hb))
  have hf : f = .sign y x k := congrArg LCell.fml heq
  have hh : e.isHeld = true := congrArg LCell.held heq
  cases e with
  | free => cases hh
  | held => exact hf ▸ he

variable {p p' : PartR} {l : Lbl ℤ World Formula}

/-- Only allocation adds a formula. Acquire and release can change the
state of a lock while retaining its formula. -/
private theorem origin {a : ℤ} {f : Formula} {e : LockE PartR}
    (ha : TAct sem T p l T' p') (he : T'.lk.val a = some (f, e)) :
    (∃ d, T.lk.val a = some (f, d)) ∨ ∃ r, l = .newlock a f r := by
  cases ha with
  | fork | stop | join | detach => exact Or.inl ⟨e, he⟩
  | newlock b R r =>
    by_cases h : a = b
    · subst a
      simp only [Tbl.lkIns, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq] at he
      exact Or.inr ⟨r, by rw [he.1]⟩
    · exact Or.inl ⟨e, by simpa only [Tbl.lkIns, FMap.val_insert_of_ne _ h] using he⟩
  | acquire b cl r _ _ hprev | release b cl r _ _ hprev =>
    by_cases h : a = b
    · subst a
      simp only [Tbl.lkIns, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq] at he
      exact Or.inl ⟨_, he.1 ▸ hprev⟩
    · exact Or.inl ⟨e, by simpa only [Tbl.lkIns, FMap.val_insert_of_ne _ h] using he⟩
  | destroy b =>
    by_cases h : a = b
    · subst a
      simp [Tbl.lkDel] at he
    · exact Or.inl ⟨e, by simpa only [Tbl.lkDel, FMap.val_erase_of_ne _ h] using he⟩

private theorem act (hB : Bounded T y x n) (ha : TAct sem T p l T' p')
    (hg : T.Agree z) (hp : Sub p z) (hy : y ∉ l.made) : Bounded T' y x n := by
  constructor
  · intro c e k he hk
    rcases origin ha he with ⟨d, hd⟩ | ⟨r, rfl⟩
    · exact hB.credit hd hk
    · exact (hy (Finset.mem_singleton_self _)).elim
  · intro ℓ k e he
    rcases origin ha he with ⟨d, hd⟩ | ⟨r, rfl⟩
    · exact hB.sign hd
    · obtain ⟨_, _, _, ⟨c, hk, rfl⟩, hj, _⟩ := ha.newlock_inv
      obtain ⟨d, hd⟩ := seal_lock hg ((Sub.of_join_left hj).trans hp)
      exact hB.credit hd hk

variable {X : Type} {σ σ' : Config X} {g g' : PartR} {t : ℤ}

theorem lock_origin {M : Machine ℤ sig World} {B N : Finset ℤ}
    {a : ℤ} {f : Formula} {e : LockE PartR} (hs : Step M sem σ g t B N σ') (ha : a ∉ B)
    (he : σ'.lk.val a = some (f, e)) : ∃ d, σ.lk.val a = some (f, d) := by
  cases hs with
  | base | stop | stopRest | ret => exact ⟨e, he⟩
  | fork _ _ _ _ _ _ ht =>
    cases ht
    exact ⟨e, he⟩
  | join _ ht | detach _ ht | acquire _ ht | release _ ht | destroy _ ht =>
    rcases origin ht he with h | ⟨_, h⟩
    · exact h
    · cases h
  | newlock _ ht =>
    rcases origin ht he with h | ⟨_, h⟩
    · exact h
    · cases h
      exact (ha (Finset.mem_singleton_self _)).elim

theorem free_sub {f : Formula} (hf : FitsAt sem σ g z)
    (hl : σ.lk.val ℓ = some (f, .free p)) : Sub p z := by
  obtain ⟨_, _, hj⟩ := hf.prod.take (Cfg.lock_mem_slots.2 (FMap.mem_dom_of_eq_some hl))
  rw [Cfg.part_lock_of hl] at hj
  exact Sub.of_join_left hj

private theorem actor_sub {c : Code X} (hf : FitsAt sem σ g z) (ht : σ.pool.val t = some (c, p)) :
    Sub p z := by
  obtain ⟨_, _, hj⟩ := hf.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  exact Sub.of_join_left hj

theorem step {M : Machine ℤ sig World} {B N : Finset ℤ}
    (hB : Bounded σ.toTbl y x n) (hf : FitsAt sem σ g z)
    (hs : Step M sem σ g t B N σ') (hy : y ∉ B) : Bounded σ'.toTbl y x n := by
  cases hs with
  | base | stopRest | ret => exact hB
  | stop => exact ⟨hB.credit, hB.sign⟩
  | fork _ _ _ _ _ _ ha =>
    cases ha
    exact ⟨hB.credit, hB.sign⟩
  | join ht ha | detach ht ha | acquire ht ha | release ht ha | destroy ht ha | newlock ht ha =>
    exact act hB ha hf.agree (actor_sub hf ht) hy

theorem move {m : MvLbl ℤ World Formula X}
    (hB : Bounded σ.toTbl y x n) (hf : FitsAt sem σ g z)
    (hm : Move sem σ g m σ' g') (hy : y ∉ m.made) : Bounded σ'.toTbl y x n := by
  cases hm with
  | quiet | cont => exact hB
  | node ha =>
    cases ha with
    | gone => exact hB
    | fork _ _ ht | stop _ _ _ _ _ ht =>
      cases ht
      exact ⟨hB.credit, hB.sign⟩
    | node _ ht =>
      obtain ⟨_, _, hj⟩ := hf.prod.take Cfg.env_mem_slots
      exact act hB ht hf.agree (Sub.of_join_left hj) hy

variable [Nominal ℤ X] {M : Machine ℤ sig World}
  {E : Env ℤ World Formula X} [MulAction (FinPerm ℤ) E.Q]
  {G : Finset ℤ} {s s' : Finset ℤ × Config X × E.Q}

theorem reach (hB : Bounded s.2.1.toTbl y x n) (hE : E.Named G) (hy : y ∈ s.1)
    (hr : (sys M sem E).Reach s s') : Bounded s'.2.1.toTbl y x n := by
  suffices y ∈ s'.1 ∧ Bounded s'.2.1.toTbl y x n from this.2
  induction hr with
  | refl => exact ⟨hy, hB⟩
  | tail _ ht ih =>
    rcases ht with hs | ⟨acc, hm⟩
    · cases hs with
      | mk hf hs hd =>
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ih.1), step ih.2 hf hs ?_⟩
        exact Finset.disjoint_right.mp hd (Finset.mem_union_left _ ih.1)
    · cases hm with
      | mk hf hmv hm _ hd =>
        refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ih.1), move ih.2 hf hm ?_⟩
        exact fun h => Finset.disjoint_right.mp hd (Finset.mem_union_left _ ih.1)
          (hE.fresh _ _ _ _ acc _ hmv h)

end SSA.LocalDivergence.Relay.Proofs.Bound
