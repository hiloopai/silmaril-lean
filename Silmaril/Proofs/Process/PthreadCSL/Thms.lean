module

public import Silmaril.Process.PthreadCSL.Defs

/-! # Disjoint ownership, primitive safety and linear join -/

public section

namespace Silmaril.Process.PthreadCSL.Proofs

open Mt.Csl Mt.Pthread

variable {A V : Type} {L : HProp A V} {h g : Heap A V} {k t u : Nat} {kind : Kind}

private theorem combined (s : MutexSt) (h : Heap A V) :
    Heap.union (packet none (some s) h) (packet (some s) none Heap.empty) =
      packet (some s) (some s) h := by
  funext a
  cases a with
  | inl b => cases b <;> rfl
  | inr a => simp [packet, Heap.union, Heap.empty]

private theorem separate (s : MutexSt) (h : Heap A V) :
    Heap.Disjoint (packet none (some s) h) (packet (some s) none Heap.empty) := by
  intro a
  cases a with
  | inl b => cases b <;> simp [packet]
  | inr a => exact Or.inr rfl

private theorem move {m n : Memory A V} {s z : MutexSt}
    (src : (store k).Agrees (packet (some s) (some s) h) m)
    (dst : n.1.mtx k = z) (same : n.2 = m.2) :
    (store k).Keeps (packet (some s) (some s) h) m n ∧
      Heap.DomLe (packet (some z) (some z) h) (packet (some s) (some s) h) ∧
      (store k).Agrees (packet (some z) (some z) h) n := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (b|a) he
    · cases b <;> cases he
    · simp only [store, same]
  · rintro (b|a) ha
    · cases b <;> rfl
    · exact ha
  · rintro (b|a) v hv
    · cases b <;> simpa [store, dst, packet] using hv
    · simpa only [store, same] using src (.inr a) v hv

/-- Retain any disjoint private heap across a primitive. A primitive can
change only its original domain, so it cannot steal the frame. -/
theorem prim_frame {M : Type} {S : Store M A V} {p : PrimSpec M}
    {K : Nat → Heap A V → Prop} {args : List Nat} {f : Heap A V}
    (ok : PrimOk (S := S) L p K t args h) (sep : Heap.Disjoint h f) :
    PrimOk (S := S) L p
      (fun r w => ∃ h', K r h' ∧ Heap.Disjoint h' f ∧ w = Heap.union h' f)
      t args (Heap.union h f) := by
  intro i inv dj m ag
  have splitF (a : A) (live : f a ≠ none) : h a = none ∧ i a = none := by
    have hl := (sep a).resolve_right live
    exact ⟨hl, (dj a).resolve_left (by simpa [Heap.union, hl] using live)⟩
  have smaller : Heap.Disjoint h i := by
    intro a
    by_cases e : f a = none
    · simpa [Heap.union, e] using dj a
    · exact .inl (splitF a e).1
  have agree : S.Agrees (Heap.union h i) m := by
    intro a v hv
    by_cases e : f a = none
    · apply ag a v
      simpa [Heap.union, e] using hv
    · obtain ⟨l, r⟩ := splitF a e
      simp [Heap.union, l, r] at hv
  obtain ⟨safe, result⟩ := ok i inv smaller m agree
  refine ⟨safe, fun r n step => ?_⟩
  obtain ⟨keeps, j, z, dis, dom, agree', iz, post⟩ := result r n step
  have fresh (a : A) (live : f a ≠ none) : j a = none ∧ z a = none := by
    obtain ⟨l, r⟩ := splitF a live
    have h := dom a
    cases e : j a <;> cases e' : z a <;> simp [Heap.union, l, r, e, e'] at h ⊢
  refine ⟨?_, Heap.union j f, z, ?_, ?_, ?_, iz, j, post, ?_, rfl⟩
  · intro a h
    by_cases e : f a = none
    · apply keeps a
      simpa [Heap.union, e] using h
    · obtain ⟨l, r⟩ := splitF a e
      simp [Heap.union, l, r, e] at h
  · intro a
    by_cases e : f a = none
    · simpa [Heap.union, e] using dis a
    · exact .inr (fresh a e).2
  · intro a
    by_cases e : f a = none
    · simpa [Heap.union, e] using dom a
    · obtain ⟨l, r⟩ := splitF a e
      obtain ⟨l', r'⟩ := fresh a e
      simp [Heap.union, l, r, l', r']
  · intro a v hv
    by_cases e : f a = none
    · apply agree' a v
      simpa [Heap.union, e] using hv
    · obtain ⟨l, r⟩ := splitF a e
      obtain ⟨l', r'⟩ := fresh a e
      rw [keeps a (by simp [Heap.union, l, r])]
      apply ag a v
      simpa [Heap.union, l, r, l', r'] using hv
  · intro a
    by_cases e : f a = none
    · exact .inr e
    · exact .inl (fresh a e).1

/-- Disjoint parts cannot both claim the mutex, even with empty payloads. -/
theorem unique_ticket : ¬ Heap.Disjoint (held kind t h) (held kind u g) := by
  intro d
  rcases d (.inl true) with bad | bad <;> cases bad

/-- Blocking lock and trylock, for NORMAL and ERRORCHECK. -/
theorem acquire_ok (nr : kind ≠ .recursive) (poll : Bool) :
    PrimOk (S := store k) (Invariant kind L) (lift (acquireSpec poll))
      (obtained kind poll L t) t [k] Heap.empty := by
  intro i inv dj m agree
  refine ⟨?_, ?_⟩
  · cases poll <;> exact id
  intro r n ⟨step, same⟩
  cases inv with
  | @available h hp =>
    have src : m.1.mtx k = idle kind :=
      Sum.inl.inj (Option.some.inj (agree (.inl false) _ rfl))
    have data : r = 0 ∧ n.1.mtx k = taken kind t := by
      cases poll <;> simp [acquireSpec, mutexLock, mutexTrylock, arg, src, idle] at step
      all_goals exact ⟨step.1, by rw [step.2]; simp [Mt.Pthread.set, taken, idle]⟩
    obtain ⟨keeps, dom, ag⟩ := move (s := idle kind) (h := h) agree data.2 same
    refine ⟨keeps, held kind t h, _, separate _ _, ?_, ?_, .occupied t, .inl ⟨data.1, h, hp, rfl⟩⟩
    · rw [held, combined]; exact dom
    · simpa only [held, combined] using ag
  | occupied u =>
    have src : m.1.mtx k = taken kind u :=
      Sum.inl.inj (Option.some.inj (agree (.inl false) _ rfl))
    have data : n.1 = m.1 ∧ (if poll then r = EBUSY else kind = .errorcheck ∧ r = EDEADLK) := by
      cases poll <;>
        simp [acquireSpec, mutexLock, mutexTrylock, arg, src, taken, idle, MutexSt.take, nr] at step
      · exact ⟨step.2.2.2, step.2.1, step.2.2.1⟩
      · exact ⟨step.2, step.1⟩
    have eq : n = m := Prod.ext data.1 same
    subst n
    exact ⟨fun _ _ => rfl, _, _, dj, fun _ ha => ha, agree, .occupied u, .inr ⟨rfl, data.2⟩⟩

/-- The ticket rules out undefined NORMAL unlock and ERRORCHECK permission failure. -/
theorem release_ok (restored : L h) :
    PrimOk (S := store k) (Invariant kind L) (lift mutexUnlock)
      (fun r w => r = 0 ∧ w = Heap.empty) t [k] (held kind t h) := by
  intro i inv dj m agree
  cases inv with
  | available _ => rcases dj (.inl true) with bad | bad <;> cases bad
  | occupied u =>
    have src : m.1.mtx k = taken kind t :=
      Sum.inl.inj (Option.some.inj (agree (.inl true) _ rfl))
    have admin : m.1.mtx k = taken kind u :=
      Sum.inl.inj (Option.some.inj (agree (.inl false) _ rfl))
    have eq : t = u := Option.some.inj (congrArg MutexSt.owner (src.symm.trans admin))
    subst u
    rw [held, combined] at agree ⊢
    refine ⟨fun bad => bad.2 (by simp [arg, src, taken, MutexSt.take]), ?_⟩
    intro r n ⟨step, same⟩
    simp [mutexUnlock, arg, src, taken, MutexSt.take] at step
    have dst : n.1.mtx k = idle kind := by rw [step.2]; simp [Mt.Pthread.set, MutexSt.drop, idle]
    obtain ⟨keeps, dom, ag⟩ := move agree dst same
    exact ⟨keeps, Heap.empty, _, fun _ => .inl rfl, dom, ag, .available restored, step.1, rfl⟩

/-- Successful join collects the value, removes the entry, and preserves
all other thread entries. A second join before reuse is invalid. -/
theorem join_collect {m n : PSt} (step : Mt.Pthread.join.step t [u] m 0 n) :
    ∃ v, m.thr u = some ⟨.exited v, false⟩ ∧ joined.step t [] n v n ∧
      n.thr u = none ∧ Mt.Pthread.join.fault t [u] n ∧ ∀ a ≠ u, n.thr a = m.thr a := by
  rcases step with ⟨_, bad, _⟩ | ⟨ne, _, v, exited, rfl⟩
  · cases bad
  · refine ⟨v, exited, ?_, ?_, ⟨ne, ?_⟩, ?_⟩
    · simp [joined, Mt.Pthread.set]
    · simp [Mt.Pthread.set, arg]
    · simp [Mt.Pthread.set]
    · intro a h; simp [Mt.Pthread.set, arg, h]

end Silmaril.Process.PthreadCSL.Proofs
