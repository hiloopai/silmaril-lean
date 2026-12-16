module

public import Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Proofs

open Silmaril.X86.MemoryModel.Tso
open SSA.RAModelBridge (Scheduler)

private def unpack (p : SSA.Val Nat × SSA.RA.View Nat) : SSA.Val Nat × RA.View := (p.1, p.2.ts)

private def fetch (s : RA.State Nat) (a k : Nat) : Option (SSA.Val Nat × RA.View) :=
  (s.history k).bind fun msg => (msg.data a).map fun b => (value b, msg.release)

private structure Match (s : RA.State Nat) (m : SSA.RAModelBridge.Memory Nat) : Prop where
  wf : m.WF
  clock : m.clock.ts = s.latest
  thread : ∀ t, (m.view (.inl t)).ts = s.view t
  msgs : ∀ a ∈ m.heap.dom, ∀ k, ((m.log a).msg k).map unpack = fetch s a k
  stamp : ∀ a k v U, (m.log a).msg k = some (v, U) → U.ts a = k
  frame : ∀ a ∉ m.heap.dom, RA.finalMem s a = none

variable {s s' : RA.State Nat} {m : SSA.RAModelBridge.Memory Nat} {w : SSA.Heap Nat} {u : Mem}

private theorem start (eq : agrees u w) : Match (RA.initial u) (SSA.RAModelBridge.Memory.initial w) := by
  refine ⟨SSA.RAModelBridge.initial_wf w, rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro a ha k
    have nz := (w.hdom a).mp ha
    rw [eq a] at nz
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (by simpa using nz : u a ≠ none)
    by_cases hz : k = 0 <;>
      simp [SSA.RAModelBridge.Memory.initial, SSA.RA.Hist.add, SSA.RA.Hist.empty, RA.initial, fetch, hz, eq a, hb,
        unpack, SSA.RA.View.zero]
  · intro a k v U h
    by_cases hz : k = 0
    · subst k
      simp [SSA.RAModelBridge.Memory.initial, SSA.RA.Hist.add] at h
      rw [← h.2]; rfl
    · simp [SSA.RAModelBridge.Memory.initial, SSA.RA.Hist.add, SSA.RA.Hist.empty, hz] at h
  · intro a ha
    have := SSA.Heap.val_eq_none (h := w) ha
    simpa [eq a] using this

private theorem Match.finish (h : Match s m) : agrees (RA.finalMem s) m.heap := by
  intro a
  by_cases ha : a ∈ m.heap.dom
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp ((m.heap.hdom a).mp ha)
    obtain ⟨U, eq⟩ := h.wf.value a v hv
    have msg := congrArg (Option.map Prod.fst) (h.msgs a ha (m.clock.ts a))
    rw [eq, h.clock] at msg
    simpa [hv, unpack, fetch, RA.finalMem, RA.atView, Option.map_map, Function.comp_def] using msg
  · simp [SSA.Heap.val_eq_none ha, h.frame a ha]

private theorem span_one (a x : Nat) : RA.InSpan a 1 x ↔ x = a := by
  unfold RA.InSpan; omega

private theorem read {t a : Nat} {b : Byte} (h : Match s m) (ha : a ∈ m.heap.dom)
    (st : RA.Step s (.load t a [b]) s') :
    ∃ d, access m (.load t a [b]) d ∧ d.heap.dom = m.heap.dom ∧ Match s' d := by
  obtain ⟨src, rfl, data, bounds⟩ := RA.load_sources st
  have own := (bounds a (by simp [RA.InSpan])).1
  have found : fetch s a (src a) = some (value b, RA.released s (src a)) := by
    cases hm : s.history (src a) with
    | none => simp [readMem, RA.atView, hm] at data
    | some M =>
      cases hb : M.data a <;> simp_all [readMem, RA.atView, fetch, RA.released]
  rw [← h.msgs a ha] at found
  obtain ⟨⟨c, U⟩, hu, eq⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨rfl, rel⟩ := Prod.mk.inj eq
  change U.ts = _ at rel
  have self := h.stamp a _ _ _ hu
  let d := m.install (.inl t) (m.view (.inl t) ⊔ U)
  have acc : SSA.RAModelBridge.Access m t (SSA.Std.readA a) ∅ (value b) d :=
    .read ha (by rw [h.thread]; exact own) hu
  refine ⟨d, acc, rfl, SSA.RAModelBridge.access_wf h.wf acc, h.clock, ?_, h.msgs, h.stamp, h.frame⟩
  intro v
  by_cases hv : v = t
  · subst v
    simp only [d, SSA.RAModelBridge.Memory.install, RA.load, Function.update_self]
    funext x
    change max ((m.view (.inl t)).ts x) (U.ts x) = _
    by_cases hx : x = a
    · subst x; simp [self, h.thread, own, span_one]
    · simp [h.thread, rel, hx, span_one, RA.acquire, RA.join, max_comm]
  · simpa [d, SSA.RAModelBridge.Memory.install, RA.load, hv] using h.thread v

private theorem write {t a : Nat} {b : Byte} (h : Match s m) (ha : a ∈ m.heap.dom)
    (st : RA.Step s (.store t a [b]) s') :
    ∃ d, access m (.store t a [b]) d ∧ d.heap.dom = m.heap.dom ∧ Match s' d := by
  cases st with
  | store _ _ _ k pos fresh later =>
    have own := later a (by simp [RA.InSpan])
    have fr : (m.log a).msg k = none := by
      simpa [fetch, fresh] using h.msgs a ha k
    let V := (m.view (.inl t)).set a k
    have adv : V.ts = RA.advance (s.view t) a [b] k := by
      funext x
      by_cases hx : x = a <;> simp [V, SSA.RA.View.set, RA.advance, span_one, hx, h.thread, own.le]
    let d := m.write t a (value b) k
    have dom : d.heap.dom = m.heap.dom := by
      unfold d SSA.RAModelBridge.Memory.write
      split <;> simp [ha]
    have acc : SSA.RAModelBridge.Access m t (SSA.Std.writeA a (value b)) ∅ PUnit.unit d :=
      .write ha (by rw [h.thread]; exact own) fr
    refine ⟨d, acc, dom, SSA.RAModelBridge.access_wf h.wf acc, ?_, ?_, ?_, ?_, ?_⟩
    · funext x
      by_cases hx : x = a <;> simp [d, SSA.RAModelBridge.Memory.write, SSA.RA.View.set,
        RA.store, RA.advance, span_one, hx, h.clock]
    · intro v
      by_cases hv : v = t
      · simpa [d, SSA.RAModelBridge.Memory.write, hv, RA.store, V] using adv
      · simpa [d, SSA.RAModelBridge.Memory.write, hv, RA.store] using h.thread v
    · rw [dom]
      intro x hx n
      by_cases he : x = a
      · subst x
        by_cases hn : n = k
        · subst n
          simp [d, SSA.RAModelBridge.Memory.write, SSA.RA.Hist.add, fetch, RA.store, entryByte, unpack]
          exact adv
        · simpa [d, SSA.RAModelBridge.Memory.write, SSA.RA.Hist.add, hn, fetch, RA.store] using h.msgs a ha n
      · have outside := (RA.entry_none a [b] x).mpr (by simpa [span_one] using he)
        by_cases hn : n = k
        · subst n
          simpa [d, SSA.RAModelBridge.Memory.write, he, fetch, RA.store, outside, fresh] using h.msgs x hx k
        · simpa [d, SSA.RAModelBridge.Memory.write, he, hn, fetch, RA.store] using h.msgs x hx n
    · intro x n v U eq
      by_cases he : x = a
      · subst x
        by_cases hn : n = k
        · subst n
          simp [d, SSA.RAModelBridge.Memory.write, SSA.RA.Hist.add] at eq
          simp [← eq.2, SSA.RA.View.set]
        · exact h.stamp _ _ _ _ (by simpa [d, SSA.RAModelBridge.Memory.write, SSA.RA.Hist.add, hn] using eq)
      · exact h.stamp _ _ _ _ (by simpa [d, SSA.RAModelBridge.Memory.write, he] using eq)
    · rw [dom]
      intro x hx
      have ne : x ≠ a := fun eq => hx (eq.symm ▸ ha)
      have step := RA.Step.store s t a [b] k pos fresh later
      rw [(RA.store_frame step (by simpa [span_one] using ne)).2]
      exact h.frame x hx

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {c d : SSA.RAModelBridge.Config Nat X}
  {e : XEvent Nat} {es : List (XEvent Nat)} {σ τ : Scheduler Nat X}

theorem turn_step (h : turn root c e d) : SSA.RAModelBridge.Step root c ∅ d := by
  rcases c with ⟨q, w, k⟩
  rcases d with ⟨q', w', k'⟩
  obtain ⟨issue, acc, same⟩ := h
  refine ⟨?_, Finset.disjoint_empty_left _, by simpa using same⟩
  cases issue with
  | read node | write node => exact .base node acc (Finset.disjoint_empty_left _)

theorem erase (h : Execution (turn root) c es d) : SSA.RAModelBridge.Run root c ∅ d := by
  induction h with
  | nil => exact .refl _
  | cons st _ ih => simpa using SSA.Machine.Chain.step (turn_step st) ih

private theorem current (h : Match s m) (st : RA.Step s e s')
    (issue : Issue root σ e τ) (ok : mapped m.heap e) (curr : SSA.RAModelBridge.Current root σ m) :
    SCStep (RA.finalMem s) e (RA.finalMem s') := by
  cases issue with
  | @read i a b κ node =>
    have bound := curr i (.inl SSA.Std.SEOp.read) a κ a node rfl ok
    rw [h.clock, h.thread] at bound
    have data := RA.load_latest st (by intro x hx; rw [(span_one _ _).mp hx]; exact bound)
    rw [(RA.load_frame st).2]
    exact .load _ _ _ _ data
  | @write i a b κ node =>
    have bound := curr i (.inl SSA.Std.SEOp.write) (a, value b) κ a node rfl ok
    rw [h.clock, h.thread] at bound
    rw [(RA.store_latest st (by intro x hx; rw [(span_one _ _).mp hx]; exact bound)).1]
    exact .store _ _ _ _

private theorem simulate_step (h : Match s m) (st : RA.Step s e s')
    (issue : Issue root σ e τ) (ok : mapped m.heap e) :
    ∃ n, access m e n ∧ n.heap.dom = m.heap.dom ∧ Match s' n := by
  cases issue with
  | read => exact read h ok st
  | write => exact write h ok st

private theorem remap {w w' : SSA.Heap Nat} (eq : w.dom = w'.dom) (h : mapped w e) :
    mapped w' e := by
  unfold mapped at *
  split at h <;> simp_all

private theorem address (node : Issue root c.pool e τ) (safe : ¬ SSA.RAModelBridge.Faults root c) :
    mapped c.mem.heap e := by
  have good : ¬ (SSA.Std.model Nat).Mt.PoolFault c.pool c.mem.heap :=
    fun bad => safe ⟨∅, c, .refl _, .inl bad⟩
  cases node with
  | @read i a b κ here =>
    change a ∈ c.mem.heap.dom
    by_contra absent
    apply good
    refine .base here ((SSA.Std.mt_step .read a _).trans ?_)
    rw [SSA.Std.step_read, SSA.Heap.val_eq_none absent]; rfl
  | @write i a b κ here =>
    change a ∈ c.mem.heap.dom
    by_contra absent
    apply good
    refine .base here ((SSA.Std.mt_step .write (a, value b) _).trans ?_)
    rw [SSA.Std.step_write, ite_eq_right absent]; rfl

private theorem simulate (ctrl : Execution (Issue root) σ es τ)
    (eq : c.pool = σ) (mem : Execution RA.Step s es s') (h : Match s c.mem)
    (ok : (∀ e ∈ es, mapped c.mem.heap e) ∨ ¬ SSA.RAModelBridge.Faults root c) :
    ∃ d, Execution (turn root) c es d ∧ d.pool = τ ∧ agrees (RA.finalMem s') d.mem.heap ∧
      (SSA.RAModelBridge.Certified root c → Execution SCStep (RA.finalMem s) es (RA.finalMem s')) := by
  induction ctrl generalizing s c with
  | nil =>
    cases mem
    exact ⟨c, .nil _, eq, h.finish, fun _ => .nil _⟩
  | @cons a b _ e es node _ ih =>
    rw [← eq] at node
    cases mem with
    | cons st tail =>
      have here := ok.elim (fun all => all e (.head _)) (address node)
      obtain ⟨w', acc, dom, hh⟩ := simulate_step h st node here
      let v : SSA.RAModelBridge.Config Nat X := ⟨b, w', c.known⟩
      have go : turn root c e v := ⟨node, acc, rfl⟩
      have more : (∀ x ∈ es, mapped v.mem.heap x) ∨ ¬ SSA.RAModelBridge.Faults root v := by
        rcases ok with all | safe
        · exact .inl (fun x hx => remap dom.symm (all x (.tail e hx)))
        · right; rintro ⟨B, f, rest, bad⟩
          exact safe ⟨_, f, .step (turn_step go) rest, bad⟩
      obtain ⟨d, hd, halt, heap, sc⟩ := ih (c := v) rfl tail hh more
      exact ⟨d, .cons go hd, halt, heap, fun hc =>
        .cons (current h st node here (SSA.RAModelBridge.certified_current hc))
          (sc (SSA.RAModelBridge.step_certified hc (turn_step go)))⟩

theorem execution (ctrl : Execution (Issue root) c.pool es τ)
    (mem : Execution RA.Step (RA.initial u) es s')
    (init : c.mem = SSA.RAModelBridge.Memory.initial w) (eq : agrees u w)
    (ok : (∀ e ∈ es, mapped w e) ∨ ¬ SSA.RAModelBridge.Faults root c) :
    ∃ d, Execution (turn root) c es d ∧ d.pool = τ ∧ agrees (RA.finalMem s') d.mem.heap ∧
      (SSA.RAModelBridge.Certified root c → Execution SCStep u es (RA.finalMem s')) := by
  have h : Match (RA.initial u) c.mem := init.symm ▸ start eq
  exact simulate ctrl rfl mem h (by rw [init]; exact ok)

end Silmaril.Machine.MemInterface.V2.Sail.SchedulerRA.Proofs
