module

public import Silmaril.SSA.RoundSides.Table.Defs

/-! Table actions in Neel Krishnaswami's SC model. Independent separation proof. -/

public section

namespace SSA.Pool.RoundSides.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {D₀ : Finset A} {m : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {T U : Tbl A W F} {p q r : Part A W F} {a : A} {Q : F} {l : Lbl A W F}

theorem holds_join (h : Join p q r) :
    m.holds sym i r ↔ m.holds sym i p ∧ m.holds sym i q := by
  simp only [Sides.holds, keys_join h, Finset.mem_union, or_imp, forall_and]

private theorem empty : m.holds sym i (emp : Part A W F) := by simp [Sides.holds]

omit [Infinite A] [Nominal A F] in
private theorem handle : m.holds sym i (hdl W a Q) ↔ m.permits sym i a := by simp [Sides.holds]

omit [Infinite A] [Nominal A F] in
private theorem share {c : LCell F} : m.holds sym i (cell W a c) ↔ m.permits sym i a := by
  simp [Sides.holds]

private theorem thIns (h : Table sem D₀ m sym T) {e : ThrE (Part A W F)}
    (fresh : Entry D₀ m sym a Q e.part) : Table sem D₀ m sym (T.thIns a (Q, e)) := by
  refine ⟨?_, h.lock, h.future⟩
  intro b R f hb
  by_cases eq : b = a
  · subst b
    simp only [Tbl.thIns, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩
    exact fresh
  · exact h.thread b R f (by simpa [Tbl.thIns, eq] using hb)

private theorem lkIns (h : Table sem D₀ m sym T) {e : LockE (Part A W F)}
    (fresh : Entry D₀ m sym a Q e.part)
    (future : sym = false → a ∈ m.inside → PostSafe sem m Q) : Table sem D₀ m sym (T.lkIns a (Q, e)) := by
  refine ⟨h.thread, ?_, ?_⟩
  all_goals
    intro b R f hb
    by_cases eq : b = a
    · subst b
      simp only [Tbl.lkIns, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩
      assumption
    · simp only [Tbl.lkIns, FMap.val_insert_of_ne _ eq] at hb
      first | exact h.lock b R f hb | exact h.future b R f hb

private theorem thDel (h : Table sem D₀ m sym T) : Table sem D₀ m sym (T.thDel a) := by
  refine ⟨?_, h.lock, h.future⟩
  intro b R f hb
  by_cases eq : b = a
  · simp [Tbl.thDel, eq] at hb
  · exact h.thread b R f (by simpa [Tbl.thDel, eq] using hb)

private theorem lkDel (h : Table sem D₀ m sym T) : Table sem D₀ m sym (T.lkDel a) := by
  refine ⟨h.thread, ?_, ?_⟩
  all_goals
    intro b R f hb
    by_cases eq : b = a
    · simp [Tbl.lkDel, eq] at hb
    · simp only [Tbl.lkDel, FMap.val_erase_of_ne _ eq] at hb
      first | exact h.lock b R f hb | exact h.future b R f hb

omit [NomSepAlg A W] in
private theorem deposit (named : TokNamed sem) (sep : m.Separate D₀)
    (old : a ∉ m.inside → a ∉ m.outside → supp Q ⊆ D₀) (sat : p ∈ sem Q)
    (access : m.permits sym i a) (sender : m.holds sym i p)
    (back : i = false → a ∈ m.inside → m.holds sym true p) : Entry D₀ m sym a Q p := by
  refine ⟨old, ?_⟩
  intro k ok b hb
  have bound := named Q p sat (keys_tokens p hb)
  cases i <;> cases k
  · exact sender b hb
  · by_cases own : a ∈ m.inside
    · exact back rfl own b hb
    · exact Finset.disjoint_left.mp sep.initialOut (old own ok bound)
  · intro two
    exact Finset.disjoint_left.mp sep.initialIn (old (ok two) access bound)
  · exact sender b hb

theorem stop_table (named : TokNamed sem) (sep : m.Separate D₀) (h : Table sem D₀ m sym T)
    (e : T.th.val a = some (Q, .running)) (sat : p ∈ sem Q) (hp : m.holds sym i p)
    (ok : m.canStop sym i (.stop a p)) : Table sem D₀ m sym (T.thIns a (Q, .stopped p)) :=
  thIns h (deposit named sep (h.thread _ _ _ e).original sat ok.1 hp ok.2)

omit [Infinite A] [DecidableEq A] in
private theorem made (sep : m.Separate D₀) (ha : a ∈ if i then m.inside else m.outside) :
    m.permits sym i a ∧ (a ∈ m.inside ∨ a ∈ m.outside) := by
  cases i
  · exact ⟨fun _ => Finset.disjoint_right.mp sep.entries ha, Or.inr ha⟩
  · exact ⟨Finset.disjoint_left.mp sep.entries ha, Or.inl ha⟩

theorem action (named : TokNamed sem) (fixed : sym = false → FixedKeys sem)
    (sep : m.Separate D₀) (h : Table sem D₀ m sym T)
    (act : TAct sem T p l U q) (src : m.holds sym i p)
    (alloc : m.assigned i l) (stop : m.canStop sym i l) :
    Table sem D₀ m sym U ∧ m.holds sym i q := by
  cases act with
  | fork a Q _ j =>
    obtain ⟨ok, own⟩ := made (sym := sym) sep (alloc (Finset.mem_singleton_self a))
    exact ⟨thIns h ⟨fun hx hy => (own.elim hx hy).elim, fun _ _ => empty⟩,
      (holds_join j).mpr ⟨src, handle.mpr ok⟩⟩
  | stop a Q r e sat j =>
    obtain ⟨hr, hq⟩ := (holds_join j).mp src
    exact ⟨stop_table named sep h e sat hr stop, hq⟩
  | join a Q r j e k =>
    obtain ⟨h₀, ha⟩ := (holds_join j).mp src
    exact ⟨thDel h, (holds_join k).mpr ⟨h₀, (h.thread _ _ _ e).stored i (handle.mp ha)⟩⟩
  | detach _ _ _ j _ _ _ => exact ⟨thDel h, ((holds_join j).mp src).1⟩
  | newlock a Q r _ _ sat j k =>
    have born := alloc (Finset.mem_singleton_self a)
    obtain ⟨ok, own⟩ := made (sym := sym) sep born
    obtain ⟨hr, h₀⟩ := (holds_join j).mp src
    have back : a ∈ m.inside → m.holds sym true r := by
      intro ha
      cases i
      · exact (Finset.disjoint_left.mp sep.entries ha born).elim
      · exact hr
    have entry := deposit named sep (fun hx hy => (own.elim hx hy).elim) sat ok hr (fun _ => back)
    refine ⟨lkIns h entry ?_, (holds_join k).mpr ⟨h₀, share.mpr ok⟩⟩
    intro mode ha r' sat' b hb
    exact back ha b ((fixed mode Q r' r sat' sat) ▸ hb)
  | acquire a cl r _ j e k v =>
    obtain ⟨h₀, ha⟩ := (holds_join j).mp src
    have old := h.lock _ _ _ e
    have ok := share.mp ha
    exact ⟨lkIns h ⟨old.original, fun _ _ => empty⟩ (h.future _ _ _ e),
      (holds_join v).mpr ⟨(holds_join k).mpr ⟨h₀, share.mpr ok⟩, old.stored i ok⟩⟩
  | release a cl r _ j e sat k v =>
    obtain ⟨h₀, ha⟩ := (holds_join j).mp src
    obtain ⟨hr, h₁⟩ := (holds_join k).mp h₀
    have ok := share.mp ha
    have next := h.future _ _ _ e
    have back : i = false → a ∈ m.inside → m.holds sym true r := by
      intro eq own
      subst i
      cases sym
      · exact next rfl own _ sat
      · exact (ok rfl own).elim
    exact ⟨lkIns h (deposit named sep (h.lock _ _ _ e).original sat ok hr back) next,
      (holds_join v).mpr ⟨h₁, share.mpr ok⟩⟩
  | destroy _ _ _ j e k =>
    obtain ⟨h₀, ha⟩ := (holds_join j).mp src
    exact ⟨lkDel h, (holds_join k).mpr ⟨h₀, (h.lock _ _ _ e).stored i (share.mp ha)⟩⟩

end SSA.Pool.RoundSides.Proofs
