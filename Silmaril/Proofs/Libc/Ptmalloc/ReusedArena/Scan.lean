module

public import Silmaril.Libc.Ptmalloc.ReusedArena.Defs

/-! Proofs of the `reused_arena` scan theorems (`Silmaril.Libc.Ptmalloc.ReusedArena.Thms`). -/

public section

namespace Silmaril.Proofs.Libc.Ptmalloc.ReusedArena

open Silmaril.Libc.Ptmalloc.ReusedArena

/-! ## The blocks, inverted -/

theorem runs_head {av a : Addr} {es : List Ev} {r : St ⊕ Exit}
    (h : (block av (.head, a)).Runs es r) :
    (es = [⟨.trylock a, true⟩] ∧ r = .inr (.acquired a)) ∨
      (es = [⟨.trylock a, false⟩] ∧ r = .inl (.step, a)) := by
  cases h with
  | @vis _ _ ok _ _ h =>
    cases ok <;> dsimp only [cond] at h <;> cases h <;> simp

theorem runs_step {av a : Addr} {es : List Ev} {r : St ⊕ Exit}
    (h : (block av (.step, a)).Runs es r) :
    ∃ n c : Addr, es = [⟨.next a, n⟩, ⟨.cursor, c⟩] ∧
      r = (if n = c then .inl (.avoid, n) else .inl (.head, n)) := by
  have key : ∀ (n c : Addr) (es : List Ev),
      (if n = c then Tree.ret (Sum.inl ((Pc.avoid, n) : St))
        else Tree.ret (Sum.inl ((Pc.head, n) : St)) : Tree (St ⊕ Exit)).Runs es r →
      es = [] ∧ r = (if n = c then .inl (.avoid, n) else .inl (.head, n)) := by
    intro n c es h
    by_cases e : n = c
    · rw [ite_eq_left e] at h; cases h; exact ⟨rfl, by rw [ite_eq_left e]⟩
    · rw [ite_eq_right e] at h; cases h; exact ⟨rfl, by rw [ite_eq_right e]⟩
  cases h with
  | @vis _ _ n _ _ h =>
    cases h with
    | @vis _ _ c _ _ h =>
      obtain ⟨rfl, rfl⟩ := key n c _ h
      exact ⟨n, c, rfl, rfl⟩

theorem runs_avoid {av a : Addr} {es : List Ev} {r : St ⊕ Exit}
    (h : (block av (.avoid, a)).Runs es r) :
    (a = av ∧ ∃ n : Addr, es = [⟨.next a, n⟩] ∧ r = .inl (.wait, n)) ∨
      (a ≠ av ∧ es = [] ∧ r = .inl (.wait, a)) := by
  by_cases e : a = av
  · simp only [block, e, ite_true] at h
    cases h with
    | @vis _ _ n _ _ h =>
      dsimp only at h
      cases h
      exact .inl ⟨e, n, rfl, rfl⟩
  · simp only [block, e, ite_false] at h
    cases h
    exact .inr ⟨e, rfl, rfl⟩

theorem runs_wait {av a : Addr} {es : List Ev} {r : St ⊕ Exit}
    (h : (block av (.wait, a)).Runs es r) :
    es = [⟨.lock a, ()⟩] ∧ r = .inr (.waited a) := by
  cases h with
  | @vis _ _ u _ _ h =>
    dsimp only at h
    cases h
    exact ⟨rfl, rfl⟩

theorem probes_append (es es' : List Ev) : probes (es ++ es') = probes es ++ probes es' := by
  induction es with
  | nil => rfl
  | cons x es ih =>
    obtain ⟨r, v⟩ := x
    cases r <;> simp [probes, ih]

theorem allFailed_append {es es' : List Ev} (h : AllFailed es) (h' : AllFailed es') :
    AllFailed (es ++ es') := by
  intro a m
  rcases List.mem_append.1 m with m | m
  · exact h a m
  · exact h' a m

theorem allFailed_nil : AllFailed [] := fun _ m => by simp at m

theorem allFailed_single {x : Ev} (h : ∀ a, x ≠ ⟨.trylock a, true⟩) : AllFailed [x] := by
  intro a m
  simp only [List.mem_singleton] at m
  exact h a m.symm

/-! ## Stable rings -/

section Stable

variable {link : Addr → Addr} {c : Addr} {rest : List Addr} {av : Addr}

/-- The state after `k` blocks of a stable scan from the ring's first arena `c`. -/
def Inv (link : Addr → Addr) (c : Addr) (rest : List Addr) (av : Addr) (k : Nat)
    (es : List Ev) (t : St) : Prop :=
  AllFailed es ∧
  ((∃ i, ∃ h : i < (c :: rest).length, t = (.head, (c :: rest)[i]) ∧ k = 2 * i ∧
      probes es = (c :: rest).take i) ∨
   (∃ i, ∃ h : i < (c :: rest).length, t = (.step, (c :: rest)[i]) ∧ k = 2 * i + 1 ∧
      probes es = (c :: rest).take (i + 1)) ∨
   (t = (.avoid, c) ∧ k = 2 * (c :: rest).length ∧ probes es = c :: rest) ∨
   (t = (.wait, if c = av then link c else c) ∧ k = 2 * (c :: rest).length + 1 ∧
      probes es = c :: rest))

theorem stable_inv (hr : IsRing link (c :: rest)) {k : Nat} {es : List Ev} {t : St}
    (h : Reach av k (.head, c) es t) (env : ∀ x ∈ es, Stable link c x) :
    Inv link c rest av k es t := by
  generalize hs : ((.head, c) : St) = s₀ at h
  induction h with
  | refl => subst hs; exact ⟨allFailed_nil, .inl ⟨0, by simp, rfl, rfl, by simp [probes]⟩⟩
  | @tail k s t u es es' _ hb ih =>
    have env₁ : ∀ x ∈ es, Stable link c x := fun x m => env x (List.mem_append_left _ m)
    have env₂ : ∀ x ∈ es', Stable link c x := fun x m => env x (List.mem_append_right _ m)
    obtain ⟨fail, inv⟩ := ih env₁ hs
    rcases inv with ⟨i, hi, rfl, rfl, hp⟩ | ⟨i, hi, rfl, rfl, hp⟩ | ⟨rfl, rfl, hp⟩ | ⟨rfl, rfl, hp⟩
    · -- head: a failed trylock moves to step.
      rcases runs_head hb with ⟨_, hr'⟩ | ⟨rfl, hr'⟩
      · cases hr'
      · cases hr'
        refine ⟨allFailed_append fail (allFailed_single fun _ h => by cases h), .inr (.inl ⟨i, hi, rfl, rfl, ?_⟩)⟩
        rw [probes_append, hp]
        simp [probes, List.take_add_one]
    · -- step: the next arena, or back at the cursor.
      obtain ⟨n, c', rfl, hu⟩ := runs_step hb
      have hn : n = (c :: rest)[(i + 1) % (c :: rest).length]'(Nat.mod_lt _ (by simp)) := by
        have := env₂ ⟨.next (c :: rest)[i], n⟩ (by simp)
        simp only [Stable] at this
        rw [this, hr.succ i hi]
      have hc : c' = c := by
        have := env₂ ⟨.cursor, c'⟩ (by simp)
        exact this
      have fail' : AllFailed (es ++ [⟨.next (c :: rest)[i], n⟩, ⟨.cursor, c'⟩]) := by
        refine allFailed_append fail ?_
        intro a m
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m
        rcases m with m | m <;> cases m
      have hp' : probes (es ++ [⟨.next (c :: rest)[i], n⟩, ⟨.cursor, c'⟩]) =
          (c :: rest).take (i + 1) := by
        rw [probes_append, hp]; simp [probes]
      by_cases last : i + 1 = (c :: rest).length
      · have hn0 : n = c := by
          rw [hn]; simp only [last, Nat.mod_self]; rfl
        rw [ite_eq_left (hn0.trans hc.symm)] at hu
        cases hu
        refine ⟨fail', .inr (.inr (.inl ⟨by rw [hn0], by omega, ?_⟩))⟩
        rw [hp', last, List.take_length]
      · have lt : i + 1 < (c :: rest).length := by omega
        have hni : n = (c :: rest)[i + 1] := by
          rw [hn]; simp only [Nat.mod_eq_of_lt lt]
        have ne : n ≠ c' := by
          rw [hni, hc]
          intro e
          have := List.Nodup.eq_of_getElem_eq hr.nodup lt (j := 0) (by simp) e
          omega
        rw [ite_eq_right ne] at hu
        cases hu
        exact ⟨fail', .inl ⟨i + 1, lt, by rw [hni], by omega, hp'⟩⟩
    · -- avoid: step past the avoided arena.
      rcases runs_avoid hb with ⟨e, n, rfl, hu⟩ | ⟨e, rfl, hu⟩
      · cases hu
        have hn : n = link c := by
          have := env₂ ⟨.next c, n⟩ (by simp)
          exact this
        refine ⟨allFailed_append fail (allFailed_single fun _ h => by cases h),
          .inr (.inr (.inr ⟨by rw [ite_eq_left e, hn], rfl, ?_⟩))⟩
        rw [probes_append, hp]; simp [probes]
      · cases hu
        refine ⟨by simpa using fail, .inr (.inr (.inr ⟨by rw [ite_eq_right e], rfl, by simpa using hp⟩))⟩
    · -- wait: never continues.
      exact absurd (runs_wait hb).2 (by simp)

theorem stable_bound (hr : IsRing link (c :: rest)) {k : Nat} {es : List Ev} {t : St}
    (h : Reach av k (.head, c) es t) (env : ∀ x ∈ es, Stable link c x) :
    k ≤ 2 * (rest.length + 1) + 1 := by
  obtain ⟨_, inv⟩ := stable_inv hr h env
  rcases inv with ⟨i, hi, _, rfl, _⟩ | ⟨i, hi, _, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · simp only [List.length_cons] at hi; simp only [Addr] at *; omega
  · simp only [List.length_cons] at hi; simp only [Addr] at *; omega
  · simp
  · simp

theorem stable_runs (hr : IsRing link (c :: rest)) {es : List Ev} {e : Exit}
    (h : Runs av (.head, c) es e) (env : ∀ x ∈ es, Stable link c x) :
    (∃ i, ∃ hi : i < (c :: rest).length, e = .acquired (c :: rest)[i] ∧
        probes es = (c :: rest).take (i + 1) ∧
        ∃ es₁, es = es₁ ++ [⟨.trylock (c :: rest)[i], true⟩] ∧ AllFailed es₁) ∨
      (e = .waited (if c = av then link c else c) ∧ probes es = c :: rest ∧ AllFailed es) := by
  obtain ⟨k, t, es₁, es₂, hreach, hb, rfl⟩ := h
  have env₁ : ∀ x ∈ es₁, Stable link c x := fun x m => env x (List.mem_append_left _ m)
  obtain ⟨fail, inv⟩ := stable_inv hr hreach env₁
  rcases inv with ⟨i, hi, rfl, rfl, hp⟩ | ⟨i, hi, rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, hp⟩
  · rcases runs_head hb with ⟨rfl, he⟩ | ⟨_, he⟩
    · cases he
      refine .inl ⟨i, hi, rfl, ?_, es₁, rfl, fail⟩
      rw [probes_append, hp]
      simp [probes, List.take_add_one]
    · cases he
  · obtain ⟨n, c', _, hu⟩ := runs_step hb
    split at hu <;> cases hu
  · rcases runs_avoid hb with ⟨_, _, _, hu⟩ | ⟨_, _, hu⟩ <;> cases hu
  · obtain ⟨rfl, he⟩ := runs_wait hb
    cases he
    refine .inr ⟨rfl, ?_, allFailed_append fail (allFailed_single fun _ h => by cases h)⟩
    rw [probes_append, hp]; simp [probes]

end Stable

/-! ## Live published arenas -/

section Live

variable {P : Published} {av : Addr}

theorem arena_mem {a : Addr} (ha : P.mem a) {es : List Ev}
    (h : ∀ x ∈ es, x.1.arena = none ∨ x.1.arena = some a) :
    ∀ x ∈ es, ∀ b, x.1.arena = some b → P.mem b := by
  intro x m b hb
  rcases h x m with e | e <;> rw [e] at hb <;> cases hb
  exact ha

theorem live_reach {k : Nat} {s t : St} {es : List Ev} (h : Reach av k s es t) (hs : P.mem s.2)
    (env : ∀ x ∈ es, LiveEnv P x) :
    P.mem t.2 ∧ ∀ x ∈ es, ∀ a, x.1.arena = some a → P.mem a := by
  induction h with
  | refl => exact ⟨hs, by simp⟩
  | @tail k s t u es es' _ hb ih =>
    have env₂ : ∀ x ∈ es', LiveEnv P x := fun x m => env x (List.mem_append_right _ m)
    obtain ⟨ht, hes⟩ := ih hs (fun x m => env x (List.mem_append_left _ m))
    obtain ⟨p, a⟩ := t
    have step : P.mem u.2 ∧ ∀ x ∈ es', ∀ b, x.1.arena = some b → P.mem b := by
      cases p with
      | head =>
        rcases runs_head hb with ⟨_, hu⟩ | ⟨rfl, hu⟩
        · cases hu
        · cases hu
          exact ⟨ht, arena_mem ht (by simp [Req.arena])⟩
      | step =>
        obtain ⟨n, c, rfl, hu⟩ := runs_step hb
        have hn : P.mem n := env₂ ⟨.next a, n⟩ (by simp) ht
        refine ⟨?_, arena_mem ht (by simp [Req.arena])⟩
        split at hu <;> cases hu <;> exact hn
      | avoid =>
        rcases runs_avoid hb with ⟨_, n, rfl, hu⟩ | ⟨_, rfl, hu⟩
        · cases hu
          exact ⟨env₂ ⟨.next a, n⟩ (by simp) ht, arena_mem ht (by simp [Req.arena])⟩
        · cases hu
          exact ⟨ht, by simp⟩
      | wait => exact absurd (runs_wait hb).2 (by simp)
    refine ⟨step.1, fun x m => ?_⟩
    rcases List.mem_append.1 m with m | m
    · exact hes x m
    · exact step.2 x m

theorem live_runs {s : St} {es : List Ev} {e : Exit} (h : Runs av s es e) (hs : P.mem s.2)
    (env : ∀ x ∈ es, LiveEnv P x) :
    (∀ x ∈ es, ∀ a, x.1.arena = some a → P.mem a) ∧
      P.mem e.arena := by
  obtain ⟨k, ⟨p, a⟩, es₁, es₂, hreach, hb, rfl⟩ := h
  obtain ⟨ht, hes⟩ := live_reach hreach hs (fun x m => env x (List.mem_append_left _ m))
  have env₂ : ∀ x ∈ es₂, LiveEnv P x := fun x m => env x (List.mem_append_right _ m)
  have last : (∀ x ∈ es₂, ∀ b, x.1.arena = some b → P.mem b) ∧
      P.mem e.arena := by
    cases p with
    | head =>
      rcases runs_head hb with ⟨rfl, he⟩ | ⟨_, he⟩
      · cases he
        exact ⟨arena_mem ht (by simp [Req.arena]), ht⟩
      · cases he
    | step =>
      obtain ⟨n, c, _, hu⟩ := runs_step hb
      split at hu <;> cases hu
    | avoid =>
      rcases runs_avoid hb with ⟨_, _, _, hu⟩ | ⟨_, _, hu⟩ <;> cases hu
    | wait =>
      obtain ⟨rfl, he⟩ := runs_wait hb
      cases he
      exact ⟨arena_mem ht (by simp [Req.arena]), ht⟩
  refine ⟨fun x m b hb => ?_, last.2⟩
  rcases List.mem_append.1 m with m | m
  · exact hes x m b hb
  · exact last.1 x m b hb

/-- Every footprint of an access to a published arena lies inside that arena's
`malloc_state` and is naturally aligned. -/
theorem footprint_aligned (cursorAddr : Nat) {r : Req} {a : Addr} (hr : r.arena = some a)
    (hp : P.mem a) :
    a ≤ (r.footprint cursorAddr).1 ∧
      (r.footprint cursorAddr).1 + (r.footprint cursorAddr).2 ≤ a + stateSize ∧
      (r.footprint cursorAddr).1 % (r.footprint cursorAddr).2 = 0 := by
  have al := P.aligned a hp
  cases r with
  | cursor => cases hr
  | trylock b => cases hr; show a ≤ a ∧ a + 4 ≤ a + 0x898 ∧ a % 4 = 0; simp only [Addr] at *; omega
  | lock b => cases hr; show a ≤ a ∧ a + 4 ≤ a + 0x898 ∧ a % 4 = 0; simp only [Addr] at *; omega
  | next b => cases hr; show a ≤ a + 0x870 ∧ a + 0x870 + 8 ≤ a + 0x898 ∧ (a + 0x870) % 8 = 0; simp only [Addr] at *; omega

end Live

end Silmaril.Proofs.Libc.Ptmalloc.ReusedArena
