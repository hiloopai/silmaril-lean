module

public import Silmaril.Machine.MemInterface.Logged.Regions.Defs
public import Silmaril.Machine.Block.Paths.Thms

/-! # Project a completed thread to a first exit in the branch ISA -/

public section

namespace Silmaril.Machine.MemInterface.Logged.Regions.Proofs

open V2.Free Block

variable {I : Interface} {S A L Op T B Tid M Y : Type}

theorem local_branch [DecidableEq Tid] {H : Interleaving.Handler I Tid M}
    {silent : M → M → Prop} {x y : (Tid → FreeI I Y) × M} {es} {t : Tid} {z : Y}
    (path : Trace.Runs (WithSilent H silent) x es y) (done : y.1 t = .ret z) :
    Branch (x.1 t) (localLog t es) z := by
  induction path with
  | refl => rw [done]; exact .ret _
  | cons step _ ih =>
    specialize ih done
    cases step with
    | internal => exact ih
    | request edge =>
      cases edge with
      | @reply ps u c k s r s' pending _ =>
        by_cases h : u = t
        · subst u
          simp only [Function.update_self] at ih
          simp only [pending]
          simpa [localLog] using (Branch.reply (c := c) (k := k) (r := r) ih)
        · simpa [localLog, h, Ne.symm h] using ih

variable {es : List (Exchange I)} {y : Paths.Outcome S T}

private theorem split (p : Tree I S T) (next : S → Tree I S T)
    (run : Branch (resume p next) es y) :
    (∃ t xs ys, Branch p xs (.ok t) ∧ Branch (next t) ys y ∧ es = xs ++ ys) ∨
    (∃ k, Branch p es (.error k) ∧ y = .error k) := by
  induction p generalizing es with
  | ret v =>
    cases v with
    | ok t => exact .inl ⟨t, [], es, .ret _, run, rfl⟩
    | error k => cases run; exact .inr ⟨k, .ret _, rfl⟩
  | request c k ih =>
    cases run with
    | reply tail =>
      rcases ih _ tail with ⟨t, xs, ys, hp, hq, rfl⟩ | ⟨e, hp, hy⟩
      · exact .inl ⟨t, _ :: xs, ys, .reply hp, hq, rfl⟩
      · exact .inr ⟨e, .reply hp, hy⟩

variable {P : Program I S A L Op T} {s : S}

private theorem code_branch {code : List (Paths.Occurrence L Op)}
    {post : S → Prop} {next : S → Tree I S T}
    (valid : P.isa.Valid post code s) (run : Branch (P.code next code s) es y) :
    Paths.seq (Paths.sequence P.isa.occurrence code) (fun t => Branch (next t)) s es y := by
  induction code generalizing s es with
  | nil => rw [Paths.sequence, Paths.idle_seq]; exact run
  | cons o rest ih =>
    rw [Paths.sequence, Paths.seq_assoc]
    rcases split _ _ run with ⟨t, xs, ys, hp, hq, rfl⟩ | ⟨k, hp, hy⟩
    · exact .inl ⟨t, xs, ys, ⟨valid.1, hp⟩, ih (valid.2.2.2 xs t hp).2 hq, rfl⟩
    · exact .inr ⟨k, ⟨valid.1, hp⟩, hy⟩

theorem first_exit {src : B → Paths.Source L Op} {g : Paths.Region S L B}
    [DecidablePred g.support] {a : S → Paths.Terminal T} {n : Nat}
    (wire : P.isa.Wired src g) (admit : g.admit s) (rank : g.rank (P.isa.here s) < n)
    (run : Branch (P.routed src g a n s) es y) :
    Paths.first P.isa.here g.support (P.isa.routed src g) s es y := by
  induction n generalizing s es with
  | zero => omega
  | succ n ih =>
    obtain ⟨sub, valid⟩ := wire s admit
    have inside : g.support (P.isa.here s) := valid.1.symm ▸ sub _ (.head _)
    rw [Program.routed, ite_eq_left inside] at run
    rcases code_branch valid run with ⟨t, xs, ys, hp, hq, rfl⟩ | ⟨k, hp, rfl⟩
    · by_cases ht : g.support (P.isa.here t)
      · obtain ⟨entry, lt⟩ := Paths.ISA.sequence_post valid hp ht
        exact .step inside hp (ih entry (by omega) hq)
      · rw [Program.routed.eq_def, ite_eq_right ht] at hq
        cases hq
        rw [List.append_nil]
        exact .leave inside hp ht
    · exact .leave inside hp id

end Silmaril.Machine.MemInterface.Logged.Regions.Proofs
