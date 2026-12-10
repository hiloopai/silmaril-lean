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

private theorem occurrence_eq {o : Occurrence L I} (h : M.Valid post (o :: code) s) :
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

theorem region_composition {src : B → Source L I} {g : Region S L B}
    (w : M.Wired src g) (hs : g.admit s) :
    first M.here g.support (M.routed src g) s = first M.here g.support M.dispatch s := by
  generalize he : g.rank (M.here s) = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    obtain ⟨sub, h⟩ := w s hs
    have hin : g.support (M.here s) := h.1.symm ▸ sub _ (.head _)
    rw [first_unfold _ _ _ hin, ← resume_in M.dispatch _ _ hin,
      ← resume_path _ h sub]
    apply seq_congr rfl
    intro xs t ht
    by_cases hi : g.support (M.here t)
    · obtain ⟨ht', lt⟩ := sequence_post h ht hi
      rw [resume_in _ _ _ hi, resume_in _ _ _ hi]
      exact ih _ (he ▸ lt) ht' rfl
    · rw [resume_out _ _ _ hi, resume_out _ _ _ hi]

end Silmaril.Machine.Block.Paths.Proofs
