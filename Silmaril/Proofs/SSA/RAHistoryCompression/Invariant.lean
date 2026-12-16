module

public import Silmaril.Proofs.SSA.RAHistoryCompression.Log

public section

namespace SSA.RAF.Proofs

variable {A : Type} [DecidableEq A] {J K : Archive A} {U W : RA.View A}
  {e : Event A} {x : A} {s t : ℕ} {p : Payload A}

private theorem born (he : J x = .empty) : (push J U x t .allocated x).lifetime := by
  refine .inr ⟨t, U.set x t, by simp, ?_⟩
  intro r q V hv
  by_cases hr : r = t
  · subst r
    exact ⟨le_rfl, fun _ => rfl, fun _ => by simp⟩
  · simp [RA.Hist.add_msg_ne _ _ hr, he, Log.empty, RA.Hist.empty] at hv

private theorem advance_life (h : (J x).lifetime) (hw : (J x).writes s t)
    (he : (J x).tip ≠ none) (hd : ¬(J x).dead) (hp : p ≠ .allocated) :
    (push J U x t p x).lifetime := by
  rcases h with h | ⟨a, W, ha, hall⟩
  · exact (he (by rw [h]; rfl)).elim
  have ht := hw.2.2 a (by rw [ha]; exact Option.some_ne_none _)
  refine .inr ⟨a, W, by simpa [RA.Hist.add_msg_ne _ _ ht.ne] using ha, ?_⟩
  intro r q V hv
  by_cases hr : r = t
  · subst r
    simp only [push_at, RA.Hist.add_msg_self, Option.some.injEq, Prod.mk.injEq] at hv
    exact ⟨ht.le, fun h => (hp (hv.1.trans h)).elim, fun _ => by simp⟩
  · simp only [push_at, RA.Hist.add_msg_ne _ _ hr] at hv
    obtain ⟨hle, hf, hl⟩ := hall r q V hv
    refine ⟨hle, hf, fun h => ?_⟩
    exact (hd ⟨V, by simpa [Log.tip, hl h, h] using hv⟩).elim

private theorem publish (wf : WellFormed J) (ju : Justified J U)
    (hd : ¬(J x).dead) (hw : (J x).writes (U.ts x) t) (hl : U.ts x ≤ t)
    (life : (push J U x t p x).lifetime) :
    WellFormed (push J U x t p) ∧ Justified (push J U x t p) (U.set x t) := by
  have g : Extends J (push J U x t p) := push_grows hw hd
  have hj := justified_set (justified_mono g ju) hl (p := p) (by simp)
  refine ⟨⟨?_, ?_, ?_⟩, hj⟩
  · intro y
    by_cases h : y = x
    · subst y; exact push_bound hw
    · rw [push_other _ _ h]; exact wf.bound _
  · intro y
    by_cases h : y = x
    · subst y; exact life
    · rw [push_other _ _ h]; exact wf.life _
  · intro y r q V he
    by_cases fresh : y = x ∧ r = t
    · obtain ⟨rfl, rfl⟩ := fresh
      simp only [push_at, RA.Hist.add_msg_self, Option.some.injEq, Prod.mk.injEq] at he
      rw [← he.2]
      exact ⟨hw.1, RA.View.set_ts_self .., hj⟩
    · have old : (J y).msgs.msg r = some (q, V) := by
        by_cases hy : y = x
        · subst y
          have hr : r ≠ t := fun h => fresh ⟨rfl, h⟩
          simpa [RA.Hist.add_msg_ne _ _ hr] using he
        · rwa [push_other _ _ hy] at he
      obtain ⟨hr, hv, h⟩ := wf.publication _ _ _ _ old
      exact ⟨hr, hv, justified_mono g h⟩

private theorem publish_next (wf : WellFormed J) (ju : Justified J U) (he : (J x).tip ≠ none)
    (hd : ¬(J x).dead) (hw : (J x).writes (U.ts x) t) (hp : p ≠ .allocated) :
    WellFormed (push J U x t p) ∧ Justified (push J U x t p) (U.set x t) :=
  publish wf ju hd hw ((view_bound ju (wf.bound x)).trans (hw.2.2 _ he).le)
    (advance_life (wf.life x) hw he hd hp)

theorem preserve (wf : WellFormed J) (ju : Justified J U) (step : FullStep J U e K W) :
    Extends J K ∧ WellFormed K ∧ Justified K W := by
  cases step with
  | @read x v P hl hr =>
    obtain ⟨hs, he⟩ := (reads_iff (wf.bound x) (tip_ne hl)).mp hr
    have pos := (wf.publication _ _ _ _ he).1
    obtain ⟨p, Z, hz, hle⟩ := ju x (by omega)
    rw [hs, ← Log.tip] at hz
    cases he.symm.trans hz
    rw [RA.View.sup_eq_left hle]
    exact ⟨extends_refl _, wf, ju⟩
  | write hl hw | free hl hw =>
    exact ⟨push_grows hw (not_dead hl),
      publish_next wf ju (tip_ne hl) (not_dead hl) hw (by intro he; cases he)⟩
  | @alloc x a t v he hw hw' =>
    obtain ⟨ha, hat⟩ := (alloc_times he).mp ⟨hw, hw'⟩
    have hb := view_bound ju (wf.bound x)
    rw [he] at hb
    obtain ⟨wf', ju'⟩ := publish wf ju (by simp [Log.dead, Log.tip, he, Log.empty, RA.Hist.empty])
      hw (hb.trans (Nat.zero_le _)) (born he)
    exact ⟨init_grows he ha hat, publish_next wf' ju' (by simp [Log.tip])
      (by simp [Log.dead, Log.tip]) hw' (by intro hh; cases hh)⟩

variable {I : Type} [DecidableEq I] {T S : Table I A} {es : List (Label I A)}

omit [DecidableEq A] in
private theorem justified_insert (hj : ∀ i U, T.val i = some U → Justified J U)
    (g : Extends J K) (hw : Justified K W) (i : I) :
    ∀ j U, (T.insert i W).val j = some U → Justified K U := by
  intro j U hu
  by_cases hh : j = i
  · subst j; rw [FMap.val_insert_self, Option.some.injEq] at hu; rwa [← hu]
  · rw [FMap.val_insert_of_ne _ hh] at hu
    exact justified_mono g (hj j U hu)

theorem preserve_trace (wf : WellFormed J) (hj : ∀ i U, T.val i = some U → Justified J U)
    (run : Trace FullStep J T es K S) :
    WellFormed K ∧ ∀ i W, S.val i = some W → Justified K W := by
  induction run with
  | nil => exact ⟨wf, hj⟩
  | act ht step _ ih =>
    obtain ⟨g, wf', hw⟩ := preserve wf (hj _ _ ht) step
    exact ih wf' (justified_insert hj g hw _)
  | fork ht _ _ ih =>
    exact ih wf (justified_insert hj (extends_refl _) (hj _ _ ht) _)

theorem from_empty {i : I} (run : Trace FullStep (fun _ => .empty) (FMap.single i .zero) es K S) :
    WellFormed K ∧ ∀ j W, S.val j = some W → Justified K W := by
  refine preserve_trace ⟨fun _ _ h => (h rfl).elim, fun _ => .inl rfl, fun _ _ _ _ he => by cases he⟩ ?_ run
  intro j U he
  by_cases h : j = i
  · subst j
    rw [FMap.val_single_self, Option.some.injEq] at he
    subst U; exact fun _ hx => (hx rfl).elim
  · rw [FMap.val_single_of_ne h] at he; cases he

end SSA.RAF.Proofs
