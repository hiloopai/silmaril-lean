module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
open _root_.SSA Nom SepAlg Pool RAModelBridge
open Silmaril.X86.MemoryModel.Tso MixedScheduler RaceUB
open scoped Pointwise ProdAlg

variable {X : Type} [Nominal Nat X] {s s' : Parts Nat X} {g : Piece} {o : Rights}
  {root : Nat} {q q' : Site X} {w w' : Heap Nat} {D B : Finset Nat} {m m' : Mem}

/- Interpreting the separating product. The active-slot argument follows
Silmaril's RAModelBridge visibility proof for Krishnaswami's pool. -/

omit [Nominal Nat X] in
private theorem active {i : Slot Nat} {t : Owner Nat} {x : Nat} (hi : owner i = some t)
    (hx : x ∈ (s.part g i).1.dom) : i ∈ s.slots := by
  cases i with
  | thr t =>
    rw [Cfg.thr_mem_slots]
    by_contra h
    rw [Cfg.part, FMap.not_mem_dom_iff.mp h] at hx
    exact Finset.notMem_empty _ hx
  | ent a =>
    rw [Cfg.ent_mem_slots]
    by_contra h
    rw [Cfg.part, FMap.not_mem_dom_iff.mp h] at hx
    exact Finset.notMem_empty _ hx
  | lock l =>
    rw [Cfg.lock_mem_slots]
    by_contra h
    rw [Cfg.part, FMap.not_mem_dom_iff.mp h] at hx
    exact Finset.notMem_empty _ hx
  | _ => cases hi

omit [Nominal Nat X] in
theorem exclusive {z : Piece} (fit : FitsAt (Std.thr Nat).sem s g z)
    {i j : Slot Nat} {t u : Owner Nat} (hi : owner i = some t) (hj : owner j = some u)
    {x : Nat} (a : x ∈ (s.part g i).1.dom) (b : x ∈ (s.part g j).1.dom) : i = j := by
  by_contra ne
  let _ : SepAlg Piece := (inferInstance : NomSepAlg Nat Piece).toSepAlg
  obtain ⟨_, _, _, k, _, l⟩ := BigJoin.take2 (L := Piece) (active hi a) (active hj b) ne fit.prod
  exact Heap.not_mem_right l.1 a (mem_dom_left k.1 b)

@[expose] def Marks (P : Nat → Channel Nat → Prop) (f : Slot Nat → Piece) : Prop :=
  ∀ i t, owner i = some t → ∀ x ∈ (f i).1.dom, P x (channel t)

theorem update {P : Nat → Channel Nat → Prop} {f : Slot Nat → Piece} {j : Slot Nat} {p : Piece}
    (old : Marks P f) (new : ∀ t, owner j = some t → ∀ x ∈ p.1.dom, P x (channel t)) :
    Marks P (Function.update f j p) := by
  intro i t ht
  by_cases h : i = j
  · subst i; rw [Function.update_self]; exact new t ht
  · rw [Function.update_of_ne h]; exact old i t ht

omit [Nominal Nat X] in
/-- Extend the uniquely determined permissions to a total assignment. A default
such as the previous assignment suffices for bytes outside the active slots. -/
theorem select {P : Nat → Channel Nat → Prop} {z : Piece}
    (fit : FitsAt (Std.thr Nat).sem s g z) (mark : Marks P (s.part g))
    (idle : ∀ x, ∃ u, P x u) : ∃ r, Accounts s g r ∧ ∀ x, P x (r x) := by
  have one : ∀ x, ∃ u, P x u ∧
      ∀ i t, owner i = some t → x ∈ (s.part g i).1.dom → u = channel t := by
    intro x
    by_cases used : ∃ i t, owner i = some t ∧ x ∈ (s.part g i).1.dom
    · obtain ⟨i, t, ht, hx⟩ := used
      refine ⟨_, mark i t ht x hx, ?_⟩
      intro j v hv hy
      obtain rfl := exclusive fit ht hv hx hy
      rw [Option.some.inj (ht.symm.trans hv)]
    · obtain ⟨u, hu⟩ := idle x
      exact ⟨u, hu, fun i t ht hx => (used ⟨i, t, ht, hx⟩).elim⟩
  choose r good tracks using one
  exact ⟨r, fun i t hi x hx => tracks x i t hi hx, good⟩

omit [Nominal Nat X] in
theorem accounts_exists {z : Piece} (fit : FitsAt (Std.thr Nat).sem s g z) :
    ∃ o, Accounts s g o := by
  obtain ⟨o, h, _⟩ := select (P := fun _ _ => True) fit (fun _ _ _ _ _ => trivial)
    (fun _ => ⟨.thread 0, trivial⟩)
  exact ⟨o, h⟩

theorem of_certified {c : MixedScheduler.Source X} (cert : Certified root c)
    (eq : SchedulerRA.agrees m c.mem.heap) : ∃ o, At root (site c) m o := by
  obtain ⟨_, s, g, D, rel, _, names, support, heap⟩ := cert
  obtain ⟨_, fit⟩ := rel.whole
  obtain ⟨o, h⟩ := accounts_exists fit
  exact ⟨o, _, g, D, s, eq, ⟨rel, names, support, heap⟩, h⟩

omit [Nominal Nat X] in
theorem actor {t : Nat} {c : (Std.thr Nat).Tr X} {p : Piece}
    (h : Accounts s g o) (ht : s.pool.val t = some (c, p)) :
    ∀ x ∈ p.1.dom, o x = .thread t := by
  have mark := h (.thr t) _ rfl
  rwa [Cfg.part_thr_of ht] at mark

theorem offer {e : XEvent Nat} {pool : Scheduler Nat X} (inv : SourceAt root q w g D s)
    (acc : Accounts s g o) (issue : SchedulerRA.Issue root q.pool e pool) :
    Transfer o (.mem e) o := by
  refine ⟨rfl, ?_⟩
  cases issue with
  | @read i l b κ here =>
    obtain ⟨arg, f, p, hp, e, _⟩ := inv.rel.corr.node here (fun h => nomatch h)
    obtain rfl : l = arg := e.symm
    have ok := (inv.rel.safe _ _ _ hp).unfold.base _ _ _ rfl emp p.1 (join_emp _)
    obtain ⟨_, present⟩ := Std.read_ne_none (fun hn => ok.1 ((Std.mt_step .read l p.1).trans hn))
    intro x hx
    have : x = l := by simp [Covers, span] at hx; omega
    subst x
    exact actor acc hp l (Heap.mem_dom_of_eq_some present)
  | @write i l b κ here =>
    obtain ⟨arg, f, p, hp, e, _⟩ := inv.rel.corr.node here (fun h => nomatch h)
    change arg = (l, SchedulerRA.value b) at e
    subst arg
    have ok := (inv.rel.safe _ _ _ hp).unfold.base _ _ _ rfl emp p.1 (join_emp _)
    have present := Std.write_ne_none (fun hn =>
      ok.1 ((Std.mt_step .write (l, SchedulerRA.value b) p.1).trans hn))
    intro x hx
    have : x = l := by simp [Covers, span] at hx; omega
    subst x
    exact actor acc hp l present

end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Proofs
