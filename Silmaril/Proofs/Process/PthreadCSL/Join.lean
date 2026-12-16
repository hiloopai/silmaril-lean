module

public import Silmaril.Process.PthreadCSL.Thread

/-! # Exit, blocking join and result retrieval in thread-modular CSL -/

public section

namespace Silmaril.Process.PthreadCSL.Proofs

open Mt.Csl Mt.Pthread

variable {A V : Type} {Q : Nat → HProp A V} {t u old v : Nat} {h : Heap A V}

theorem exit_ok (ready : Q v h) :
    PrimOk (S := threadStore t u) (JoinInvariant Q) (lift Mt.Pthread.exit)
      (fun r w => r = 0 ∧ w = Heap.empty) u [v] (working h) := by
  intro i inv dj m ag
  cases inv with
  | ready _ | spent => rcases dj (.inl .worker) with bad | bad <;> cases bad
  | running =>
    have src : m.1.thr u = some {} := Value.entry.inj (Option.some.inj (ag (.inl .entry) _ rfl))
    refine ⟨fun bad => bad {} src rfl, ?_⟩
    rintro r n ⟨⟨rfl, x, hx, _, eq⟩, same⟩
    have xe : x = {} := Option.some.inj (hx.symm.trans src)
    subst x
    have dst : n.1.thr u = some ⟨.exited v, false⟩ := by rw [eq]; simp [Mt.Pthread.set, arg]
    have result : n.1.jret t = m.1.jret t := by rw [eq]
    refine ⟨?_, Heap.empty, _, fun _ => .inl rfl, ?_, ?_, .ready ready, rfl, rfl⟩
    · rintro (k|a) hk
      · cases k <;> simp [threadStore, working, fragment, Heap.union, result] at hk ⊢
      · simp [threadStore, same]
    · rintro (k|a) ha
      · cases k <;> exact ha
      · simpa [Heap.union, working, fragment, Heap.empty] using ha
    · rintro (k|a) x hx
      · cases k <;> simp_all [threadStore, Heap.union, Heap.empty, fragment]
      · have prev := ag (.inr a) x (by simpa [Heap.union, working, fragment, Heap.empty] using hx)
        simpa [threadStore, same] using prev

theorem join_ok (other : u ≠ t) :
    PrimOk (S := threadStore t u) (JoinInvariant Q) (lift Mt.Pthread.join)
      (fun r w => r = 0 ∧ ∃ v h, Q v h ∧ w = collected v h) t [u] (waiting old) := by
  intro i inv dj m ag
  cases inv with
  | spent => rcases dj (.inl .waiter) with bad | bad <;> cases bad
  | running =>
    have src : m.1.thr u = some {} := Value.entry.inj (Option.some.inj (ag (.inl .entry) _ rfl))
    refine ⟨fun bad => Bool.noConfusion (bad.2 {} src), fun _ _ step => ?_⟩
    exact (join_running_blocks other (by simp [src]) step.1).elim
  | @ready v h ready =>
    have src : m.1.thr u = some ⟨.exited v, false⟩ :=
      Value.entry.inj (Option.some.inj (ag (.inl .entry) _ rfl))
    refine ⟨fun bad => Bool.noConfusion (bad.2 _ src), ?_⟩
    rintro r n ⟨step, same⟩
    simp [Mt.Pthread.join, arg, other, src] at step
    have dst : n.1.thr u = none := by rw [step.2]; simp [Mt.Pthread.set]
    have result : n.1.jret t = v := by rw [step.2]; simp [Mt.Pthread.set]
    refine ⟨?_, collected v h, _, ?_, ?_, ?_, .spent, step.1, v, h, ready, rfl⟩
    · rintro (k|a) hk
      · cases k <;> cases hk
      · simp [threadStore, same]
    · rintro (k|a)
      · cases k <;> simp [collected, fragment]
      · exact .inr rfl
    · rintro (k|a) ha
      · cases k <;> rfl
      · simpa [Heap.union, waiting, collected, fragment, Heap.empty] using ha
    · rintro (k|a) x hx
      · cases k <;> simpa [threadStore, dst, result, Heap.union, collected, fragment] using hx
      · have prev := ag (.inr a) x (by
          simpa [Heap.union, waiting, collected, fragment, Heap.empty] using hx)
        simpa [threadStore, same] using prev

theorem joined_ok :
    PrimOk (S := threadStore t u) (JoinInvariant Q) (lift joined)
      (fun r w => r = v ∧ w = collected v h) t [] (collected v h) := by
  intro i inv dj m ag
  have value : m.1.jret t = v := Value.result.inj (Option.some.inj (ag (.inl .result) _ rfl))
  refine ⟨id, ?_⟩
  rintro r n ⟨⟨e, eq⟩, same⟩
  have he : n = m := Prod.ext eq same
  subst n
  exact ⟨fun _ _ => rfl, _, _, dj, fun _ ha => ha, ag, inv, e.trans value, rfl⟩

/-- A real create transition admits the three disjoint initial parts.
The worker can start with an arbitrary payload heap. -/
theorem created {m n : PSt} (create : createRel u m n) (payload : Heap A V) :
    ∃ i, JoinInvariant Q i ∧ Heap.Disjoint (working payload) (waiting (n.jret t)) ∧
      Heap.Disjoint (Heap.union (working payload) (waiting (n.jret t))) i ∧
      (threadStore t u).Agrees (Heap.union (Heap.union (working payload) (waiting (n.jret t))) i)
        (n, payload) := by
  have live : n.thr u = some {} := by rw [create.2]; simp [Mt.Pthread.set]
  refine ⟨_, .running, ?_, ?_, ?_⟩
  · rintro (k|a)
    · cases k <;> simp [working, waiting, fragment]
    · exact .inr rfl
  · rintro (k|a)
    · cases k <;> simp [working, waiting, fragment, Heap.union]
    · exact .inr rfl
  · rintro (k|a) x hx
    · cases k <;> simpa [working, waiting, fragment, Heap.union, threadStore, live] using hx
    · simpa [working, waiting, fragment, Heap.union, threadStore, Heap.empty] using hx

/-- A concrete create/exit/join schedule for any fresh ID and return value. -/
theorem join_run (m : PSt) (fresh : m.thr u = none) (other : u ≠ t) (v : Nat) :
    ∃ n p z, createRel u m n ∧ Mt.Pthread.exit.step u [v] n 0 p ∧
      Mt.Pthread.join.step t [u] p 0 z ∧ joined.step t [] z v z ∧ z.thr u = none := by
  let n := {m with thr := Mt.Pthread.set m.thr u (some {}), tls := Mt.Pthread.set m.tls u (fun _ => 0)}
  let p := {n with thr := Mt.Pthread.set n.thr u (some ⟨.exited v, false⟩)}
  let z := {p with thr := Mt.Pthread.set p.thr u none, jret := Mt.Pthread.set p.jret t v}
  refine ⟨n, p, z, ⟨fresh, rfl⟩, ⟨rfl, {}, ?_, rfl, rfl⟩, .inr ⟨other, rfl, v, ?_, rfl⟩, ?_, ?_⟩
  · simp [n, Mt.Pthread.set]
  · simp [p, Mt.Pthread.set, arg]
  · simp [z, joined, Mt.Pthread.set]
  · simp [z, Mt.Pthread.set]

end Silmaril.Process.PthreadCSL.Proofs
