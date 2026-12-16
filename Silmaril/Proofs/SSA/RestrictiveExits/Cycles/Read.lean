module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Loop

/-! No productive marks are observable on read-only paths. -/

@[expose] public section
namespace SSA.HeapTest

variable {𝔸 X Y : Type} [DecidableEq 𝔸] {f : X → Cmd 𝔸 (Y ⊕ X)}
  {P : X → State 𝔸 → Prop} {U : Y → State 𝔸 → Prop} {Q : X → Prop} {V : Y → Prop}
  {x : X} {s : State 𝔸}

variable (ok : ∀ x t, P x t → Good False (Q x) (Sum.elim U P) (Sum.elim V Q) t (f x))

include ok in
private theorem event {i : X × State 𝔸} {t b y} (p : P i.1 s) (q : Q i.1) (h : Above s i.2)
    (e : (f i.1 i.2).out b (y, t)) :
    b = false ∧ Above s t ∧ Sum.elim U P y s ∧ Sum.elim V Q y ∧ Same s (f i.1) (pureC y) := by
  obtain ⟨_|z, k, l⟩ := (ok _ _ p).read q
  · rw [k _ h] at e
    exact e.elim
  rw [k _ h] at e
  obtain ⟨hb, g, rfl, a⟩ := pure_out.mp e
  exact ⟨hb, h.trans ⟨g.1, a.symm⟩, (l _ rfl).1, (l _ rfl).2, k⟩

include ok in
private theorem trace_read {i j : X × State 𝔸} {b} (w : Walk (back (round f)) i b j)
    (p : P i.1 s) (q : Q i.1) (h : Above s i.2) :
    b = false ∧ Above s j.2 ∧ P j.1 s ∧ Q j.1 ∧
      ∀ y, Same s (loop f j.1) (pureC y) → Same s (loop f i.1) (pureC y) := by
  induction w with
  | nil => exact ⟨rfl, h, p, q, fun _ => id⟩
  | cons e _ ih =>
    obtain ⟨rfl, u, v, z, k⟩ := event ok p q h (round_back.mp e)
    obtain ⟨rfl, g, l, m, n⟩ := ih v z u
    refine ⟨rfl, g, l, m, fun y a => ?_⟩
    have r := k.after (g := Sum.elim now (loop f)) (g' := fun _ => pureC y) (n y a)
    rw [← loop_step, pure_seq, show wait (pureC (𝔸 := 𝔸) y) = pureC y from wait_run ..] at r
    exact r

include ok in
theorem loop_good (p : P x s) : Good False (Q x) U V s (loop f x) := by
  refine ⟨loop_safe (fun x t u => (ok x t u).safe) p, False.elim, fun q => ?_⟩
  by_cases hit : ∃ t, Above s t ∧ ∃ b y, (loop f x t).out b y
  · obtain ⟨t, h, _, y, _, _, i, w, e, _⟩ := hit
    obtain ⟨_, u, v, z, k⟩ := trace_read ok w p q h
    obtain ⟨_, _, l, m, n⟩ := event ok v z u (round_done.mp e)
    have r := n.after (g := Sum.elim now (loop f)) (g' := fun _ => now y.1) (fun _ _ => rfl)
    rw [← loop_step, pure_seq, wait_now] at r
    exact ⟨some y.1, k _ r, fun _ a => (Option.some.inj a) ▸ ⟨l, m⟩⟩
  refine ⟨none, ?_, by simp⟩
  intro t h
  ext
  · exact iff_false_intro (fun e => hit ⟨t, h, _, _, e⟩)
  · apply iff_false_intro
    rintro (⟨_, j⟩|⟨_, _, w, e⟩)
    · obtain ⟨_, w, _⟩ := j.step
      cases (trace_read ok w p q h).1
    · obtain ⟨_, u, v, z, _⟩ := trace_read ok w p q h
      obtain ⟨o, k, _⟩ := (ok _ _ v).read z
      simp only [done, round, liftCmd, Ans.map_mark, k _ u] at e
      cases o <;> exact e.elim

end SSA.HeapTest
