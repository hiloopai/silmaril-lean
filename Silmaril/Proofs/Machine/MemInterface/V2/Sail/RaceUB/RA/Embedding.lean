module

public import Silmaril.Machine.MemInterface.V2.Sail.RaceUB.RA.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Proofs

open Silmaril.X86.MemoryModel.Tso
open Protocol

variable {T : Type}

/-- Choose a timestamp above every issued stamp. All publishable views
remain bounded by the bytewise maxima, so loads can choose those maxima. -/
private structure Bounded (s : RAState T) (k : Nat) : Prop where
  latest : ∀ x, s.bytes.latest x < k
  fresh : ∀ j, k ≤ j → s.bytes.history j = none
  thread : ∀ t x, s.bytes.view t x ≤ s.bytes.latest x
  mutex : ∀ l x, s.mutex l x ≤ s.bytes.latest x
  fence : ∀ x, s.bytes.fenceView x ≤ s.bytes.latest x
  msg : ∀ j x, RA.released s.bytes j x ≤ s.bytes.latest x

private theorem bounded_initial (m : Mem) : Bounded (RAState.embed (RA.initial (T := T) m)) 1 := by
  refine ⟨fun _ => Nat.zero_lt_one, ?_, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl, ?_⟩
  · intro j h
    simp [RAState.embed, RA.initial, show j ≠ 0 by omega]
  · intro j x
    by_cases eq : j = 0 <;> simp [RAState.embed, RA.initial, RA.released, eq]

variable [DecidableEq T] {s : RAState T} {k : Nat}

private theorem bounded_transfer (h : Bounded s k) (src dst : Channel T) :
    Bounded (s.transfer src dst) k := by
  have bound (c : Channel T) (x : Nat) : s.view c x ≤ s.bytes.latest x := by
    cases c with
    | thread t => exact h.thread t x
    | mutex l => exact h.mutex l x
  cases dst with
  | thread t =>
    refine ⟨h.latest, h.fresh, ?_, h.mutex, h.fence, h.msg⟩
    intro u x
    by_cases eq : u = t
    · subst u
      simp only [RAState.transfer, Function.update_self, RA.join]
      exact max_le (bound _ x) (bound _ x)
    · simpa [RAState.transfer, eq] using h.thread u x
  | mutex l =>
    refine ⟨h.latest, h.fresh, h.thread, ?_, h.fence, h.msg⟩
    intro j x
    by_cases eq : j = l
    · subst j
      simp only [RAState.transfer, Function.update_self, RA.join]
      exact max_le (bound _ x) (bound _ x)
    · simpa [RAState.transfer, eq] using h.mutex j x

private theorem bounded_store (h : Bounded s k) (t : T) (a : Nat) (bs : List Byte) :
    Bounded { s with bytes := RA.store s.bytes t a bs k } (k + 1) := by
  have mono (x : Nat) := RA.advance_mono s.bytes.latest a bs k x
  have writer (x : Nat) :
      RA.advance (s.bytes.view t) a bs k x ≤ RA.advance s.bytes.latest a bs k x := by
    unfold RA.advance
    split
    · exact max_le_max (h.thread t x) le_rfl
    · exact h.thread t x
  refine ⟨?_, ?_, ?_, fun l x => (h.mutex l x).trans (mono x),
    fun x => (h.fence x).trans (mono x), ?_⟩
  · intro x
    have := h.latest x
    simp only [RA.store, RA.advance]
    split <;> omega
  · intro j hj
    simpa [RA.store, show j ≠ k by omega] using h.fresh j (by omega)
  · intro u x
    by_cases eq : u = t
    · subst u
      simpa [RA.store] using writer x
    · simpa [RA.store, eq] using (h.thread u x).trans (mono x)
  · intro j x
    by_cases eq : j = k
    · subst j
      simpa [RA.store, RA.released] using writer x
    · simpa [RA.store, RA.released, eq] using (h.msg j x).trans (mono x)

private theorem store_heap (h : Bounded s k) (t : T) (a : Nat) (bs : List Byte)
    (hs : RA.Step s.bytes (.store t a bs) (RA.store s.bytes t a bs k)) :
    RA.finalMem (RA.store s.bytes t a bs k) = writeMem (RA.finalMem s.bytes) a bs := by
  funext x
  by_cases hx : RA.InSpan a bs.length x
  · have ne : entryByte a bs x ≠ none := fun he => (RA.entry_none ..).mp he hx
    cases eq : entryByte a bs x with
    | none => exact (ne eq).elim
    | some b =>
      simp [writeMem, RA.finalMem, RA.atView, RA.store, RA.advance, ite_eq_left hx,
        (h.latest x).le, eq]
  · simpa [writeMem, (RA.entry_none ..).mpr hx] using (RA.store_frame hs hx).2

private theorem simulate_mem {e : XEvent T} {u : Mem} (h : Bounded s k)
    (sc : SCStep (RA.finalMem s.bytes) e u) (ordinary : ∀ t a xs ys, e ≠ .rmw t a xs ys) :
    ∃ v j, RAStep s (.mem e) v ∧ RA.finalMem v.bytes = u ∧ Bounded v j := by
  cases sc with
  | rmw => exact (ordinary _ _ _ _ rfl).elim
  | store t a bs =>
    have step := RA.Step.store s.bytes t a bs k ((Nat.zero_le _).trans_lt (h.latest 0))
      (h.fresh k le_rfl) (fun x _ => (h.thread t x).trans_lt (h.latest x))
    exact ⟨_, k + 1, .mem s step, store_heap h t a bs step, bounded_store h t a bs⟩
  | fence t =>
    have hf (x : Nat) := max_le (h.thread t x) (h.fence x)
    refine ⟨_, k, .mem s (.fence ..), rfl, h.latest, h.fresh, ?_, h.mutex, hf, h.msg⟩
    intro j x
    by_cases eq : j = t
    · simpa [RA.fence, RA.join, eq] using hf x
    · simpa [RA.fence, eq] using h.thread j x
  | load t a bs hr =>
    have hi (x : Nat) := RA.acquire_le s.bytes s.bytes.latest (s.bytes.view t) a bs.length x
      (s.bytes.latest x) (h.thread t x) (fun y _ => h.msg (s.bytes.latest y) x)
    have step := RA.Step.load s.bytes t a bs s.bytes.latest hr (fun x _ => ⟨hi x, le_rfl⟩)
    refine ⟨_, k, .mem s step, rfl, h.latest, h.fresh, ?_, h.mutex, h.fence, h.msg⟩
    intro j x
    by_cases eq : j = t
    · subst j
      simp only [RA.load, Function.update_self]
      split
      · exact le_rfl
      · exact hi x
    · simpa [RA.load, eq] using h.thread j x

private theorem simulate {m u : Mem} {as : List (Action T)}
    (run : Execution Protocol.step m as u)
    (ordinary : ∀ t a xs ys, .mem (.rmw t a xs ys) ∉ as)
    (eq : RA.finalMem s.bytes = m) (h : Bounded s k) :
    ∃ v, Execution RAStep s as v ∧ RA.finalMem v.bytes = u := by
  induction run generalizing s k with
  | nil => exact ⟨s, .nil _, eq⟩
  | @cons m b u e es hs _ ih =>
    have tail := fun t a xs ys (hm : .mem (.rmw t a xs ys) ∈ es) =>
      ordinary t a xs ys (List.mem_cons_of_mem _ hm)
    cases e with
    | mem e =>
      subst m
      obtain ⟨v, j, hv, eq', hj⟩ := simulate_mem h hs (fun t a xs ys eq =>
        ordinary t a xs ys (by rw [eq]; exact List.mem_cons_self ..))
      obtain ⟨w, rest, result⟩ := ih tail eq' hj
      exact ⟨w, .cons hv rest, result⟩
    | sync t op =>
      let src := (op.edge t).1
      let dst := (op.edge t).2
      have eq' : RA.finalMem (s.transfer src dst).bytes = b := by
        cases dst <;> exact eq.trans hs.symm
      obtain ⟨w, rest, result⟩ := ih tail eq' (bounded_transfer h src dst)
      exact ⟨w, .cons (.sync ..) rest, result⟩

variable {Q : Type} {P : Control.Program (extended T) T Q} {q q' : Q × World T}
    {as : List (Action T)} {m u : Mem}

private theorem ordinary (sched : Visible.Runs (schedule P) q as q') (t : T)
    (a : Nat) (xs ys : List Byte) : .mem (.rmw t a xs ys) ∉ as := by
  obtain ⟨zs, run, rfl⟩ := sched
  induction zs generalizing q with
  | nil => simp [Visible.events]
  | cons z zs ih =>
    obtain ⟨b, step, rest⟩ := Cslib.LTS.MTr.cons_iff.mp run
    cases z with
    | silent => exact ih rest
    | env => exact ih rest
    | effect u e =>
      intro mem
      rcases List.mem_cons.mp mem with eq | hm
      · subst e
        obtain ⟨⟨c, r, _, ho⟩, _⟩ := step
        cases c with
        | inl c => cases ho.2.2
        | inr op => cases ho.1
      · exact ih rest hm

theorem sync_of_sc (sched : Visible.Runs (schedule P) q as q') (sc : Execution Protocol.step m as u) :
    RARuns P q q' m as u :=
  ⟨sched, simulate sc (ordinary sched) rfl (bounded_initial m)⟩

theorem extendible (m : Mem) :
    ∃ I : RAState T → Prop, I (RAState.embed (RA.initial m)) ∧
      ∀ s, I s → ∀ a u, Protocol.step (RA.finalMem s.bytes) a u →
        (∀ t x xs ys, a ≠ .mem (.rmw t x xs ys)) →
        ∃ v, RAStep s a v ∧ RA.finalMem v.bytes = u ∧ I v := by
  refine ⟨fun s => ∃ k, Bounded s k, ⟨1, bounded_initial m⟩, ?_⟩
  rintro s ⟨k, h⟩ a u sc ordinary
  cases a with
  | mem e =>
    obtain ⟨v, j, st, eq, hv⟩ := simulate_mem h sc (fun t x xs ys he => ordinary t x xs ys (congrArg _ he))
    exact ⟨v, st, eq, j, hv⟩
  | sync t op =>
    refine ⟨_, .sync .., ?_, k, bounded_transfer h _ _⟩
    cases (op.edge t).2 <;> exact sc.symm

end Silmaril.Machine.MemInterface.V2.Sail.RaceUB.Proofs
