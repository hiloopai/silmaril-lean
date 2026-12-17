module

public import Silmaril.SSA.RoundSides.State.Thms

/-! Thread transitions in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

variable {N : Finset A} {t : A} {c : Tree (thrSigF A F S).R X} {p : Part A W F}

omit [Infinite A] [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem setThread (h : Private m sym σ) (own : t ∈ m.inside → t ∈ m.ids)
    (hp : m.holds sym (m.selected t) p) : Private m sym (σ.setThr t c p) := by
  refine ⟨?_, h.result⟩
  intro a d r eq
  by_cases ha : a = t
  · subst a
    simp only [Cfg.setThr, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq] at eq
    exact ⟨own, eq.2 ▸ hp⟩
  · exact h.live _ _ _ (by simpa [Cfg.setThr, ha] using eq)

omit [Infinite A] [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem dropThread (h : Private m sym σ) : Private m sym (σ.dropThr t) := by
  refine ⟨?_, h.result⟩
  intro a d r eq
  by_cases ha : a = t
  · simp [Cfg.dropThr, ha] at eq
  · exact h.live _ _ _ (by simpa [Cfg.dropThr, ha] using eq)

omit [Infinite A] [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem returned (h : Private m sym σ) (ht : σ.pool.val t = some (c, p))
    (allow : sym = true → t ∉ m.ids) {x : X} : Private m sym ((σ.dropThr t).putOut t x p) := by
  refine ⟨(dropThread (t := t) h).live, ?_⟩
  intro a y r eq
  by_cases ha : a = t
  · subst a
    simp only [Cfg.putOut, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq] at eq
    obtain ⟨_, rfl⟩ := eq
    obtain ⟨who, ok⟩ := h.live _ _ _ ht
    refine ⟨fun mode own => allow mode (who own), ?_⟩
    intro b hb mode
    have sel : m.selected t = false := by simp [Sides.selected, allow mode]
    rw [sel] at ok
    exact ok b hb mode
  · exact h.result _ _ _ (by simpa [Cfg.putOut, Cfg.dropThr, ha] using eq)

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem threadStop (h : Separated sem D₀ m sym σ g) (ht : σ.pool.val t = some (c, p)) :
    m.canStop sym (m.selected t) (.stop t p) := by
  obtain ⟨who, _⟩ := h.threads.live _ _ _ ht
  by_cases hs : t ∈ m.ids
  · simp [Sides.canStop, Sides.selected, Sides.permits, hs, Finset.disjoint_left.mp h.disjoint.threads hs]
  · have notIn : t ∉ m.inside := fun x => hs (who x)
    simp [Sides.canStop, Sides.selected, Sides.permits, hs, notIn]

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
private theorem threadAction (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (h : Separated sem D₀ m sym σ g) {l : Lbl A W F} {U : Tbl A W F}
    {d : Tree (thrSigF A F S).R X} {p' : Part A W F} (ht : σ.pool.val t = some (c, p))
    (act : TAct sem σ.toTbl p l U p') (alloc : m.assigned (m.selected t) l)
    (stop : m.canStop sym (m.selected t) l) :
    Separated sem D₀ m sym ((σ.withTbl U).setThr t d p') g := by
  obtain ⟨who, ok⟩ := h.threads.live _ _ _ ht
  obtain ⟨tab, dst⟩ := action named fixed h.disjoint h.table act ok alloc stop
  exact ⟨h.disjoint, tab, setThread ⟨h.threads.live, h.threads.result⟩ who dst, h.observer⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
private theorem execute (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (h : Separated sem D₀ m sym σ g) (st : Step M sem σ g t B N τ)
    (alloc : B ∩ (τ.th.dom ∪ τ.lk.dom) ⊆ if m.selected t then m.inside else m.outside)
    (child : ∀ a ∈ B ∩ τ.pool.dom, m.selected a = m.selected t)
    (guard : sym = true → t ∈ m.ids → t ∉ τ.out.dom) :
    Separated sem D₀ m sym τ g := by
  cases st with
  | base ht _ _ _ _ =>
    obtain ⟨who, ok⟩ := h.threads.live _ _ _ ht
    exact ⟨h.disjoint, h.table, setThread h.threads who ok, h.observer⟩
  | stop ht _ e hp =>
    have tab := stop_table named h.disjoint h.table e hp (h.threads.live _ _ _ ht).2 (threadStop h ht)
    exact ⟨h.disjoint, tab, ⟨(dropThread (t := t) h.threads).live, h.threads.result⟩, h.observer⟩
  | stopRest =>
    exact ⟨h.disjoint, h.table, ⟨(dropThread (t := t) h.threads).live, h.threads.result⟩, h.observer⟩
  | ret ht =>
    refine ⟨h.disjoint, h.table, returned h.threads ht ?_, h.observer⟩
    exact fun mode mem => guard mode mem (by simp [Cfg.putOut])
  | join ht act | detach ht act | acquire ht act | release ht act | destroy ht act =>
    exact threadAction named fixed h ht act (Finset.empty_subset _) trivial
  | newlock ht act =>
    refine threadAction named fixed h ht act ?_ trivial
    cases act
    simpa [Sides.assigned, Lbl.made, Cfg.withTbl, Cfg.setThr, Tbl.lkIns] using alloc
  | @fork P Q κ p pc pp pp' z a U ht _ _ j _ _ act _ _ =>
    have born : m.assigned (m.selected t) (.fork a Q : Lbl A W F) := by
      cases act
      simpa [Sides.assigned, Lbl.made, Cfg.withTbl, Cfg.setThr, Cfg.setTok, Tbl.thIns] using alloc
    have sel := child a (by simp [Cfg.setTok, Cfg.setThr, Cfg.withTbl])
    have own : a ∈ m.inside → a ∈ m.ids := by
      intro ha
      have fresh := born (Finset.mem_singleton_self a)
      cases e : m.selected t
      · rw [e] at fresh
        exact (Finset.disjoint_left.mp h.disjoint.entries ha fresh).elim
      · exact of_decide_eq_true (sel.trans e)
    obtain ⟨who, ok⟩ := h.threads.live _ _ _ ht
    obtain ⟨hc, hp⟩ := (holds_join j).mp ok
    obtain ⟨tab, dst⟩ := action named fixed h.disjoint h.table act hp born trivial
    have first := setThread (c := κ (.inr .unit)) h.threads own (sel.symm ▸ hc)
    have second := setThread (c := κ (.inl a)) first who dst
    exact ⟨h.disjoint, tab, ⟨second.live, second.result⟩, h.observer⟩

theorem step (hW : NomSepAlg.W1 A W) (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (h : Invariant sem E D₀ sym m (D, σ, q)) {z : Part A W F} (fit : FitsAt sem σ (E.part q) z)
    (st : Step M sem σ (E.part q) t B N τ) (fresh : Disjoint B (D ∪ supp z.1))
    (guard : sym = true → t ∈ m.ids → t ∉ τ.out.dom) :
    Invariant sem E D₀ sym (m.after t B τ) (D ∪ N ∪ supp z.1, τ, q) := by
  let n := m.after t B τ
  have dis : Disjoint B D := fresh.mono_right Finset.subset_union_left
  have sub : B ⊆ D ∪ N ∪ supp z.1 :=
    st.made_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have sel : n.selected t = m.selected t := by
    by_cases ht : t ∈ m.ids <;> simp [n, Sides.after, Sides.add, Sides.selected, ht]
  refine ⟨Known.step hW h.known (.mk fit st fresh),
    reserve h.reserved (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.inter_subset_left.trans sub) (Finset.inter_subset_left.trans sub), ?_⟩
  have prev : Separated sem D₀ n sym σ (E.part q) :=
    refresh named h (dis.mono_left Finset.inter_subset_left) (dis.mono_left Finset.inter_subset_left)
  refine execute named fixed prev st ?_ ?_ ?_
  · rw [sel]
    cases eq : m.selected t <;> simp [Sides.after, Sides.add, eq]
  · intro a ha
    rw [sel]
    have old : a ∉ m.ids := fun e => Finset.disjoint_left.mp dis (Finset.mem_inter.mp ha).1 (h.reserved.ids e)
    by_cases ht : t ∈ m.ids <;> simp [Sides.after, Sides.add, Sides.selected, ht, old, ha]
  · intro mode mem
    exact guard mode (of_decide_eq_true (sel.symm.trans (decide_eq_true mem)))

end SSA.Pool.RoundSides.Proofs
