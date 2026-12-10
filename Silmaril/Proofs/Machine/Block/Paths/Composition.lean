module

public import Silmaril.Machine.Block.Paths.Defs
public import Silmaril.Machine.Trace

@[expose] public section
namespace Silmaril.Machine.Block.Paths.Proofs

variable {S A L I E T B K : Type} {s t : S} {es : List E} {y : Outcome S T}
variable (p q r : Op S E T)

theorem idle_seq : seq idle p = p := by
  funext s es y
  simp [seq, idle]

theorem seq_idle : seq p idle = p := by
  funext s es y
  cases y <;> simp [seq, idle]

theorem seq_assoc : seq (seq p q) r = seq p (seq q r) := by
  funext s es y
  apply propext
  constructor
  · rintro (⟨t, xs, ys, h, hr, rfl⟩ | ⟨k, h, rfl⟩)
    · rcases h with ⟨u, as, bs, hp, hq, rfl⟩ | ⟨_, _, bad⟩
      · exact .inl ⟨u, as, bs ++ ys, hp, .inl ⟨t, bs, ys, hq, hr, rfl⟩,
          List.append_assoc ..⟩
      · cases bad
    · rcases h with ⟨u, xs, ys, hp, hq, rfl⟩ | h
      · exact .inl ⟨u, xs, ys, hp, .inr ⟨k, hq, rfl⟩, rfl⟩
      · exact .inr h
  · rintro (⟨u, xs, ys, hp, h, rfl⟩ | ⟨k, hp, rfl⟩)
    · rcases h with ⟨t, bs, cs, hq, hr, rfl⟩ | ⟨k, hq, rfl⟩
      · exact .inl ⟨t, xs ++ bs, cs, .inl ⟨u, xs, bs, hp, hq, rfl⟩, hr,
          (List.append_assoc ..).symm⟩
      · exact .inr ⟨k, .inl ⟨u, xs, ys, hp, hq, rfl⟩, rfl⟩
    · exact .inr ⟨k, .inr ⟨k, hp, rfl⟩, rfl⟩

theorem seq_mono {p p' q q' : Op S E T} (hp : p ≤ p') (hq : q ≤ q') :
    seq p q ≤ seq p' q' := by
  rintro s es y (⟨t, xs, ys, h, k, rfl⟩ | ⟨k, h, rfl⟩)
  · exact .inl ⟨t, xs, ys, hp _ _ _ h, hq _ _ _ k, rfl⟩
  · exact .inr ⟨k, hp _ _ _ h, rfl⟩

private theorem seq_congr {p p' q q' : Op S E T} (h : p s = p' s)
    (next : ∀ xs t, p s xs (.ok t) → q t = q' t) :
    seq p q s = seq p' q' s := by
  funext es y
  unfold seq
  rw [← h]
  apply propext
  constructor <;> rintro (⟨t, xs, ys, hp, hq, rfl⟩ | ht)
  · exact .inl ⟨t, xs, ys, hp, next xs t hp ▸ hq, rfl⟩
  · exact .inr ht
  · exact .inl ⟨t, xs, ys, hp, (next xs t hp).symm ▸ hq, rfl⟩
  · exact .inr ht

theorem sequence_append (op : K → Op S E T) (xs ys : List K) :
    sequence op (xs ++ ys) = seq (sequence op xs) (sequence op ys) := by
  induction xs with
  | nil => exact (idle_seq _).symm
  | cons k xs ih => rw [List.cons_append, sequence, sequence, ih, seq_assoc]

variable {M : ISA S A L I E T} {post : S → Prop} {code : List (Occurrence L I)}

theorem blocks_expand (M : ISA S A L I E T) (src : B → Source L I) (bs : List B) :
    sequence (M.blocks src) bs =
      sequence M.occurrence (compile (fun b => (src b).code) bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [sequence, ih, compile_cons, sequence_append, ISA.blocks]

theorem occurrence_eq {o : Occurrence L I} (h : M.Valid post (o :: code) s) :
    M.occurrence o s = M.dispatch s := by
  funext es y
  simp [ISA.occurrence, ISA.dispatch, h.1, h.2.1]

theorem prefix_simulation {suffix : List (Occurrence L I)}
    (h : M.Valid post (code ++ suffix) s) :
    sequence M.occurrence code s = M.steps code.length s := by
  induction code generalizing s with
  | nil => rfl
  | cons o rest ih =>
    exact seq_congr (occurrence_eq h) fun xs t ht => ih (h.2.2.2 xs t ht.2).2

theorem valid_cut {suffix : List (Occurrence L I)} (h : M.Valid post (code ++ suffix) s)
    (run : sequence M.occurrence code s es (.ok t)) : M.Valid post suffix t := by
  induction code generalizing s es with
  | nil => cases Except.ok.inj run.2; exact h
  | cons o rest ih =>
    rcases run with ⟨u, xs, ys, hp, hq, _⟩ | ⟨_, _, bad⟩
    · exact ih (h.2.2.2 xs u hp.2).2 hq
    · cases bad

theorem sequence_post (h : M.Valid post code s)
    (run : sequence M.occurrence code s es (.ok t)) : post t :=
  valid_cut (suffix := []) (by simpa using h) run

theorem steps_runs {n : Nat} (run : M.steps n s es y) :
    Trace.Runs (system M.here M.dispatch).step (.ok s) es y := by
  induction n generalizing s es with
  | zero => obtain ⟨rfl, rfl⟩ := run; exact .refl _
  | succ n ih =>
    rcases run with ⟨t, xs, ys, edge, tail, rfl⟩ | ⟨k, edge, rfl⟩
    · exact .cons edge (ih tail)
    · exact .single edge

theorem firstExit_runs {m : Semantics.Region.TransitionSystem S L E T} {U : L → Prop}
    (run : Semantics.Region.FirstExit m U s es t) : Trace.Runs m.step s es t := by
  induction run with
  | leave _ edge _ => exact .single edge
  | step _ edge _ ih => exact .cons edge ih

variable (here : S → L) (U : L → Prop)

private def resume (p : Op S E T) : Op S E T := fun s es y =>
  (¬ U (here s) ∧ idle s es y) ∨ first here U p s es y

private theorem resume_in (hin : U (here s)) :
    resume here U p s = first here U p s := by
  funext es y
  simp [resume, hin]

private theorem resume_out (hout : ¬ U (here s)) :
    resume here U p s = idle s := by
  funext es y
  have no : ¬ first here U p s es y := by
    intro h
    cases h with
    | leave hin _ _ => exact hout hin
    | step hin _ _ => exact hout hin
  simp [resume, hout, no]

private theorem first_unfold (hin : U (here s)) :
    first here U p s = seq p (resume here U p) s := by
  funext es y
  apply propext
  constructor
  · intro h
    cases h with
    | leave _ edge out =>
      cases y with
      | error k => exact .inr ⟨k, edge, rfl⟩
      | ok t => exact .inl ⟨t, es, [], edge, .inl ⟨out, rfl, rfl⟩, (List.append_nil _).symm⟩
    | @step _ mid _ xs ys _ edge tail =>
      cases mid with
      | ok t => exact .inl ⟨t, xs, ys, edge, .inr tail, rfl⟩
      | error _ => cases tail <;> contradiction
  · rintro (⟨t, xs, ys, edge, tail, rfl⟩ | ⟨k, edge, rfl⟩)
    · rcases tail with ⟨out, rfl, rfl⟩ | tail
      · rw [List.append_nil]
        exact .leave hin edge out
      · exact .step hin edge tail
    · exact .leave hin edge id

/-- Peel exactly the source path off the concrete first-exit judgment. -/
private theorem resume_path (h : M.Valid post code s) (sub : ∀ o ∈ code, U o.label) :
    seq (sequence M.occurrence code) (resume M.here U M.dispatch) s =
      resume M.here U M.dispatch s := by
  induction code generalizing s with
  | nil => rw [sequence, idle_seq]
  | cons o rest ih =>
    have hin : U (M.here s) := h.1.symm ▸ sub o (.head _)
    rw [sequence, seq_assoc, resume_in _ _ _ hin, first_unfold _ _ _ hin]
    exact seq_congr (occurrence_eq h) fun xs t ht =>
      ih (h.2.2.2 xs t ht.2).2 (fun a ha => sub a (.tail _ ha))

theorem block_first {b : Source L I}
    (h : M.Valid (fun t => ¬ U (M.here t)) b.code s)
    (sub : ∀ o ∈ b.code, U o.label) :
    first M.here U M.dispatch s = sequence M.occurrence b.code s := by
  have hin : U (M.here s) := h.1.symm ▸ sub _ (.head _)
  rw [← resume_in _ _ _ hin, ← resume_path _ h sub]
  calc
    _ = seq (sequence M.occurrence b.code) idle s :=
      seq_congr rfl fun _ _ ht => by
        have hout := sequence_post h ht
        exact resume_out _ _ _ hout
    _ = _ := by rw [seq_idle]

private theorem valid_mono {q : S → Prop} (hq : ∀ t, post t → q t)
    (h : M.Valid post code s) : M.Valid q code s := by
  induction code generalizing s with
  | nil => exact hq s h
  | cons o rest ih =>
    refine ⟨h.1, h.2.1, h.2.2.1, fun xs t ht => ?_⟩
    obtain ⟨fall, valid⟩ := h.2.2.2 xs t ht
    exact ⟨fall, ih valid⟩

variable {src : B → Source L I} {g : Region S L B}

theorem wired_closed (w : M.Wired src g) : M.Closed src g := by
  intro s hs
  obtain ⟨sub, h⟩ := w s hs
  exact ⟨sub, valid_mono (fun t ht hi => (ht hi).1) h⟩

open Semantics.Region (Inside FirstExit)

private theorem inside_append {m : Semantics.Region.TransitionSystem S L E T}
    {V : L → Prop} {xs ys : List E} {u : S}
    (a : Inside m V s xs t) (b : Inside m V t ys u) : Inside m V s (xs ++ ys) u := by
  induction a with
  | refl => exact b
  | step hin edge _ ih => rw [List.append_assoc]; exact .step hin edge (ih b)

private theorem inside_exit {m : Semantics.Region.TransitionSystem S L E T}
    {V : L → Prop} {xs ys : List E} {u : S}
    (a : Inside m V s xs t) (b : FirstExit m V t ys u) : FirstExit m V s (xs ++ ys) u := by
  induction a with
  | refl => exact b
  | step hin edge _ ih => rw [List.append_assoc]; exact .step hin edge (ih b)

private theorem path_inside {suffix : List (Occurrence L I)} (h : M.Valid post (code ++ suffix) s)
    (sub : ∀ o ∈ code, U o.label) (ht : U (M.here t))
    (run : sequence M.occurrence code s es (.ok t)) :
    Inside (system M.here M.dispatch) (inside U) (.ok s) es (.ok t) := by
  induction code generalizing s es with
  | nil => obtain ⟨rfl, eq⟩ := run; cases Except.ok.inj eq; exact .refl ht
  | cons o rest ih =>
    rcases run with ⟨u, xs, ys, hp, hq, rfl⟩ | ⟨_, _, bad⟩
    · have hereIn : U (M.here s) := h.1.symm ▸ sub o (.head _)
      have edge : M.dispatch s xs (.ok u) := occurrence_eq h ▸ hp
      exact .step hereIn edge
        (ih (h.2.2.2 xs u hp.2).2 (fun a ha => sub a (.tail _ ha)) hq)
    · cases bad

/-- In the absence of finite maximal runs every internally reachable state
has a normal successor in support. Iterate a choice of such successors. -/
theorem infinite_of_progress (hin : U (here s))
    (no : ∀ es y, ¬ first here U p s es y)
    (live : ∀ es t, Inside (system here p) (inside U) (.ok s) es (.ok t) →
      ¬ Semantics.Region.Stuck (system here p) (.ok t)) :
    ∃ x, Execution.Within here U p s x := by
  let Reach := {t : S // U (here t) ∧ ∃ es, Inside (system here p) (inside U) (.ok s) es (.ok t)}
  have next (a : Reach) : ∃ events, ∃ b : Reach, p a.val events (.ok b.val) := by
    obtain ⟨hi, es, run⟩ := a.property
    have moves : ∃ xs y, p a.val xs y := by
      by_contra h
      exact live es _ run ⟨fun xs y edge => h ⟨xs, y, edge⟩, fun _ bad => by cases bad⟩
    obtain ⟨xs, y, edge⟩ := moves
    have stays : inside U ((system here p).pc y) := by
      by_contra out
      exact no _ _ (inside_exit run (.leave hi edge out))
    cases y with
    | error => contradiction
    | ok t =>
      have last : Inside (system here p) (inside U) (.ok a.val) (xs ++ []) (.ok t) :=
        .step hi edge (.refl stays)
      exact ⟨xs, ⟨t, stays, _, inside_append run last⟩, edge⟩
  choose events succ edge using next
  let path : Nat → Reach := Nat.rec ⟨s, hin, [], .refl hin⟩ (fun _ a => succ a)
  exact ⟨⟨fun n => (path n).val, fun n => events (path n)⟩,
    rfl, fun n => (path n).property.1, fun n => edge (path n)⟩

variable (w : M.Closed src g)
include w

theorem admitted_inside (hs : g.admit s) : g.support (M.here s) :=
  (w s hs).2.1.symm ▸ (w s hs).1 _ (.head _)

private theorem expand_inside (hs : g.admit s)
    (run : Inside (system M.here (M.routed src g)) (inside g.support) (.ok s) es (.ok t)) :
    g.admit t ∧ Inside (system M.here M.dispatch) (inside g.support) (.ok s) es (.ok t) := by
  generalize a : Except.ok s = start, b : Except.ok t = stop at run
  induction run generalizing s t with
  | refl hin => cases a; cases b; exact ⟨hs, .refl hin⟩
  | @step _ mid _ xs ys _ edge tail ih =>
    cases a
    cases mid with
    | error => cases tail <;> contradiction
    | ok u =>
      have hu : g.support (M.here u) := by cases tail <;> assumption
      obtain ⟨sub, h⟩ := w s hs
      obtain ⟨ht, more⟩ := ih (sequence_post h edge hu) rfl b
      exact ⟨ht, inside_append (path_inside (suffix := []) _ (by simpa using h) sub hu edge) more⟩

private theorem expand_first (hs : g.admit s)
    (run : first M.here g.support (M.routed src g) s es y) :
    first M.here g.support M.dispatch s es y := by
  unfold first at run
  generalize a : Except.ok s = start at run
  induction run generalizing s with
  | @leave _ dest _ _ edge out =>
    cases a
    obtain ⟨sub, h⟩ := w s hs
    rw [← resume_in _ _ _ (admitted_inside w hs), ← resume_path _ h sub]
    cases dest with
    | error k => exact .inr ⟨k, edge, rfl⟩
    | ok u => exact .inl ⟨u, _, [], edge, .inl ⟨out, rfl, rfl⟩, (List.append_nil _).symm⟩
  | @step _ mid _ xs ys _ edge tail ih =>
    cases a
    cases mid with
    | error => cases tail <;> contradiction
    | ok u =>
      have hu : g.support (M.here u) := by cases tail <;> assumption
      obtain ⟨sub, h⟩ := w s hs
      exact inside_exit (path_inside (suffix := []) _ (by simpa using h) sub hu edge)
        (ih (sequence_post h edge hu) rfl)

private theorem cut_start (hs : g.admit s) : ∃ o, M.AtCut src g s [] s o :=
  ⟨_, s, [], [], [], _, .refl (admitted_inside w hs), rfl, ⟨rfl, rfl⟩, rfl⟩

private theorem expand_cut {o : Occurrence L I} (hs : g.admit s)
    (c : M.AtCut src g s es t o) :
    Inside (system M.here M.dispatch) (inside g.support) (.ok s) es (.ok t) ∧
      M.occurrence o t = M.dispatch t := by
  obtain ⟨u, xs, ys, pre, rest, blocks, eq, path, rfl⟩ := c
  obtain ⟨hu, run⟩ := expand_inside w hs blocks
  obtain ⟨sub, h⟩ := w u hu
  rw [eq] at sub h
  have next := valid_cut h path
  have ht : g.support (M.here t) := next.1.symm ▸ sub o (by simp)
  exact ⟨inside_append run (path_inside _ h (fun a ha => sub a (by simp [ha])) ht path),
    occurrence_eq next⟩

/-- Advance the cut by one dispatch. Close the block at a terminal or its
last transfer. Every other normal retirement stays in support. -/
private theorem advance_cut {o : Occurrence L I} {zs : List E}
    (hs : g.admit s) (c : M.AtCut src g s es t o) (edge : M.dispatch t zs y) :
    (∃ v a, y = .ok v ∧ g.support (M.here v) ∧ M.AtCut src g s (es ++ zs) v a) ∨
    (¬ inside g.support ((system M.here M.dispatch).pc y) ∧
      first M.here g.support (M.routed src g) s (es ++ zs) y) := by
  obtain ⟨u, xs, ys, pre, rest, blocks, eq, path, rfl⟩ := c
  have hu := (expand_inside w hs blocks).1
  obtain ⟨sub, h⟩ := w u hu
  rw [eq] at sub h
  have next := valid_cut h path
  rw [← occurrence_eq next] at edge
  rw [List.append_assoc]
  have finish (done : sequence M.occurrence (o :: rest) t zs y) :
      M.routed src g u (ys ++ zs) y := by
    unfold ISA.routed ISA.blocks
    rw [eq, sequence_append]
    exact .inl ⟨t, ys, zs, path, done, rfl⟩
  have hin := admitted_inside w hu
  cases y with
  | error k =>
    exact .inr ⟨id, inside_exit blocks (.leave hin (finish (.inr ⟨k, edge, rfl⟩)) id)⟩
  | ok v =>
    have one : sequence M.occurrence [o] t zs (.ok v) := by
      simpa only [sequence, seq_idle] using edge
    cases rest with
    | nil =>
      by_cases hv : g.support (M.here v)
      · have last : Inside (system M.here (M.routed src g)) (inside g.support)
            (.ok u) (ys ++ zs) (.ok v) := by
          rw [← List.append_nil (ys ++ zs)]
          exact .step hin (finish one) (.refl hv)
        exact .inl ⟨v, _, rfl, hv, v, _, [], [], _, inside_append blocks last, rfl,
          ⟨rfl, rfl⟩, (List.append_nil _).symm⟩
      · exact .inr ⟨hv, inside_exit blocks (.leave hin (finish one) hv)⟩
    | cons a tail =>
      have valid := (next.2.2.2 zs v edge.2).2
      have hv : g.support (M.here v) := valid.1.symm ▸ sub a (by simp)
      refine .inl ⟨v, a, rfl, hv, u, xs, ys ++ zs, pre ++ [o], tail, blocks, by simp [eq], ?_, rfl⟩
      rw [sequence_append]
      exact .inl ⟨t, ys, zs, path, one, rfl⟩

theorem inside_iff (hs : g.admit s) :
    Inside (system M.here M.dispatch) (inside g.support) (.ok s) es (.ok t) ↔
      ∃ o, M.AtCut src g s es t o := by
  refine ⟨fun run => ?_, fun ⟨_, c⟩ => (expand_cut w hs c).1⟩
  suffices aux : ∀ {u xs o}, M.AtCut src g s xs u o →
      Inside (system M.here M.dispatch) (inside g.support) (.ok u) es (.ok t) →
      ∃ a, M.AtCut src g s (xs ++ es) t a by
    obtain ⟨_, c⟩ := cut_start w hs
    exact aux c run
  clear run
  intro u xs o c run
  generalize a : Except.ok u = start, b : Except.ok t = stop at run
  induction run generalizing u xs o t with
  | refl => cases a; cases b; rw [List.append_nil]; exact ⟨o, c⟩
  | step _ edge tail ih =>
    cases a
    rcases advance_cut w hs c edge with ⟨v, k, rfl, _, c'⟩ | ⟨out, _⟩
    · rw [← List.append_assoc]; exact ih c' rfl b
    · cases tail <;> contradiction

theorem closed_composition (hs : g.admit s) :
    first M.here g.support (M.routed src g) s = first M.here g.support M.dispatch s := by
  funext es y
  apply propext
  refine ⟨expand_first w hs, fun run => ?_⟩
  suffices aux : ∀ {u xs o}, M.AtCut src g s xs u o →
      first M.here g.support M.dispatch u es y →
      first M.here g.support (M.routed src g) s (xs ++ es) y by
    obtain ⟨_, c⟩ := cut_start w hs
    exact aux c run
  clear run
  intro u xs o c run
  unfold first at run
  generalize a : Except.ok u = start at run
  induction run generalizing u xs o with
  | leave _ edge out =>
    cases a
    rcases advance_cut w hs c edge with ⟨_, _, rfl, hin, _⟩ | ⟨_, done⟩
    · exact (out hin).elim
    · exact done
  | step _ edge tail ih =>
    cases a
    rcases advance_cut w hs c edge with ⟨_, _, rfl, _, c'⟩ | ⟨out, _⟩
    · rw [← List.append_assoc]; exact ih c' rfl
    · cases tail <;> contradiction

theorem blocked_iff (hs : g.admit s) :
    (∃ o, M.AtCut src g s es t o ∧ ∀ xs y, ¬ M.occurrence o t xs y) ↔
      Inside (system M.here M.dispatch) (inside g.support) (.ok s) es (.ok t) ∧
      Semantics.Region.Stuck (system M.here M.dispatch) (.ok t) := by
  constructor
  · rintro ⟨o, c, no⟩
    obtain ⟨run, eq⟩ := expand_cut w hs c
    rw [eq] at no
    exact ⟨run, no, fun _ bad => by cases bad⟩
  · rintro ⟨run, no, _⟩
    obtain ⟨o, c⟩ := (inside_iff w hs).mp run
    exact ⟨o, c, by rw [(expand_cut w hs c).2]; exact no⟩

end Silmaril.Machine.Block.Paths.Proofs
