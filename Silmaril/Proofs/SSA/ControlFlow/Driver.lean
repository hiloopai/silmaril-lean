module

public import Silmaril.SSA.ControlFlow.Defs
public import Silmaril.Semantics.Region.Semantic.Thms

public section
namespace Silmaril.Proofs.SSA.ControlFlow.Driver
open Silmaril.SSA.ControlFlow
open Silmaril.SSA.ControlFlow.Driver
open Silmaril.Semantics.Region

/-- Missing addresses, ambiguous bindings and malformed argument packets
have no accepted successor. This does not assert that the machine traps. -/
theorem dispatch_iff {P L S : Type*} [DecidableEq P] {Args : L → Type*}
    (bindings : List (P × L)) (read : (l : L) → S → Option (Args l))
    (target : Option P) (store : S) (j : Jump Args) :
    dispatch? bindings read target store = some j ↔
      ∃ pc, target = some pc ∧ destinations bindings pc = [j.1] ∧ read j.1 store = some j.2 := by
  constructor
  · intro ok
    cases target with
    | none => cases ok
    | some pc =>
      simp only [dispatch?] at ok
      split at ok
      · rename_i l labels
        cases data : read l store with
        | none => simp [data] at ok
        | some value =>
          simp only [data, Option.map_some, Option.some.injEq] at ok
          subst j
          exact ⟨pc, rfl, labels, data⟩
      · cases ok
  · rintro ⟨pc, rfl, labels, data⟩
    simp [dispatch?, labels, data]

theorem terminal_of_finishes {S L E H : Type*} {T : TransitionSystem S L E H} {U : L → Prop}
    {s : S} (fin : Finishes T U s) (here : U (T.pc s)) :
    (∃ es t, FirstExit T U s es t) ∨ (∃ es t k, Inside T U s es t ∧ T.halt t k) := by
  obtain ⟨acc, progress⟩ := fin
  induction acc with
  | intro s _ ih =>
    rcases progress [] s (.refl here) with ⟨k, stop⟩ | ⟨es, t, edge⟩
    · exact .inr ⟨[], s, k, .refl here, stop⟩
    · by_cases stay : U (T.pc t)
      · rcases ih t ⟨here, stay, es, edge⟩ stay
          (fun xs v sub => progress _ v (.step here edge sub)) with
          ⟨fs, u, path⟩ | ⟨fs, u, k, path, stop⟩
        · exact .inl ⟨_, u, .step here edge path⟩
        · exact .inr ⟨_, u, k, .step here edge path, stop⟩
      · exact .inl ⟨es, t, .leave here edge stay⟩

private theorem finish_step {S L E H : Type*} {T : TransitionSystem S L E H} {U : L → Prop}
    (det : DeterministicSteps T) {s es t} (step : T.step s es t)
    (rest : U (T.pc t) → Finishes T U t) : Finishes T U s := by
  constructor
  · refine Acc.intro _ ?_
    rintro u ⟨_, inside, _, edge⟩
    cases (det.unique edge step).2
    exact (rest inside).1
  · intro _ _ path
    cases path with
    | refl => exact .inr ⟨es, t, step⟩
    | step _ edge tail =>
      cases (det.unique edge step).2
      have inside : U (T.pc t) := by cases tail <;> assumption
      exact (rest inside).2 _ _ tail

/-- In a deterministic system one actual exit gives accessibility,
progress, a unique trace and final state, and exclusion of every halt. -/
theorem determines_exit {S L E H : Type*} {T : TransitionSystem S L E H} {U : L → Prop}
    (det : DeterministicSteps T) {s es t} (path : FirstExit T U s es t) :
    Finishes T U s ∧ (∀ fs u, FirstExit T U s fs u → fs = es ∧ u = t) ∧
      (∀ fs u k, Inside T U s fs u → ¬ T.halt u k) := by
  induction path with
  | leave _ step outside =>
    refine ⟨finish_step det step (fun inside => (outside inside).elim), ?_, ?_⟩
    · intro fs u other
      cases other with
      | leave _ edge _ => exact det.unique edge step
      | step _ edge tail =>
        cases (det.unique edge step).2
        cases tail <;> contradiction
    · intro fs u k pre
      cases pre with
      | refl => exact det.noHalt step
      | step _ edge tail =>
        cases (det.unique edge step).2
        cases tail <;> contradiction
  | step _ step path ih =>
    refine ⟨finish_step det step (fun _ => ih.1), ?_, ?_⟩
    · intro fs u other
      cases other with
      | leave _ edge outside =>
        cases (det.unique edge step).2
        cases path <;> contradiction
      | step _ edge tail =>
        obtain ⟨rfl, rfl⟩ := det.unique edge step
        obtain ⟨rfl, rfl⟩ := ih.2.1 _ _ tail
        exact ⟨rfl, rfl⟩
    · intro fs u k pre
      cases pre with
      | refl => exact det.noHalt step
      | step _ edge tail =>
        cases (det.unique edge step).2
        exact ih.2.2 _ _ _ tail

variable {A B L X : Type*} {d : Driver A B L X}

/-- A larger budget cannot change a result already observed. -/
theorem run_unique {n m : Nat} {a : A} {b c : B}
    (left : d.run n a = some b) (right : d.run m a = some c) : b = c := by
  induction n generalizing a m with
  | zero => cases left
  | succ n ih =>
    cases m with
    | zero => cases right
    | succ m =>
      simp only [run] at left right
      split at left
      · cases left
      · rename_i _ h
        rw [h] at right
        exact Option.some.inj (left.symm.trans right)
      · rename_i _ h
        rw [h] at right
        exact ih left right

private theorem run_exit {a : A} {b : B} {n} (ok : d.run n a = some b) :
    FirstExit d.system internal (.inl a) [] (.inr b) := by
  induction n generalizing a with
  | zero => cases ok
  | succ n ih =>
    simp only [run] at ok
    split at ok
    · cases ok
    · rename_i b' h
      cases Option.some.inj ok
      exact .leave trivial ⟨rfl, h⟩ id
    · rename_i a' h
      exact .step (es := []) trivial ⟨rfl, h⟩ (ih ok)

private theorem exit_run {s t es} (h : FirstExit d.system internal s es t) :
    ∃ a b n, s = .inl a ∧ t = .inr b ∧ es = [] ∧ d.run n a = some b := by
  induction h with
  | @leave s t es inside edge outside =>
    cases s with
    | inr _ => exact inside.elim
    | inl a =>
      cases t with
      | inl _ => exact (outside trivial).elim
      | inr b => exact ⟨a, b, 1, rfl, rfl, edge.1, by simp [run, edge.2]⟩
  | @step s t f es rest inside edge tail ih =>
    obtain ⟨a', b, n, rfl, rfl, rfl, ok⟩ := ih
    cases s with
    | inr _ => exact inside.elim
    | inl a =>
      exact ⟨a, b, n+1, rfl, rfl, by simp [edge.1], by simp [run, edge.2, ok]⟩

/-- Exact finite behavior, including the trace and final packet. -/
theorem exit_iff (d : Driver A B L X) (a : A) (es : List Empty) (t : A ⊕ B) :
    FirstExit d.system internal (.inl a) es t ↔
      ∃ b n, t = .inr b ∧ es = [] ∧ d.run n a = some b := by
  constructor
  · intro h
    obtain ⟨a', b, n, eq, rest⟩ := exit_run h
    cases Sum.inl.inj eq
    exact ⟨b, n, rest⟩
  · rintro ⟨b, n, rfl, rfl, ok⟩
    exact run_exit ok

theorem deterministic (d : Driver A B L X) : DeterministicSteps d.system where
  unique := by
    rintro (a | b) es t fs u left right
    · exact ⟨left.1.trans right.1.symm, Option.some.inj (left.2.symm.trans right.2)⟩
    · exact left.elim
  noHalt := fun _ h => h

private theorem run_finishes {a : A} {b : B} {n} (ok : d.run n a = some b) :
    Finishes d.system internal (.inl a) :=
  (determines_exit (deterministic d) (run_exit ok)).1

/-- Determinism and the absence of halts make one finite return
sufficient for accessibility and progress on all internal paths. -/
theorem finishes_iff (d : Driver A B L X) (a : A) :
    Finishes d.system internal (.inl a) ↔ ∃ n b, d.run n a = some b := by
  constructor
  · intro h
    rcases terminal_of_finishes h trivial with ⟨es, t, path⟩ | ⟨_, _, k, _⟩
    · obtain ⟨b, n, _, _, run⟩ := (exit_iff d a es t).mp path
      exact ⟨n, b, run⟩
    · exact nomatch k
  · rintro ⟨n, b, ok⟩
    exact run_finishes ok

/-- Without progress, failure at every budget can also mean stuckness. -/
theorem diverges_iff (d : Driver A B L X) (progress : ∀ a, (d.next a).isSome) (a : A) :
    Diverges d.system internal (.inl a) ↔ ∀ n, d.run n a = none := by
  constructor
  · intro h n
    cases e : d.run n a with
    | none => rfl
    | some b => exact (finishes_not_diverges (run_finishes e) h).elim
  · intro h
    let Bad := {a : A // ∀ n, d.run n a = none}
    have more : ∀ s : Bad, ∃ t : Bad, d.next s.val = some (.inl t.val) := by
      intro s
      obtain ⟨u, next⟩ := Option.isSome_iff_exists.mp (progress s.val)
      cases u with
      | inr b => simpa [run, next] using s.property 1
      | inl a' =>
        have no : ∀ n, d.run n a' = none := fun n => by
          simpa [run, next] using s.property (n+1)
        exact ⟨⟨a', no⟩, next⟩
    let xs : Nat → Bad := Nat.rec ⟨a, h⟩ (fun _ s => Classical.choose (more s))
    exact ⟨fun n => .inl (xs n).val, fun _ => [], rfl,
      fun n => ⟨trivial, rfl, Classical.choose_spec (more (xs n))⟩⟩

/-- A representation change that commutes with each deterministic
step preserves every budget, even at back edges and failed operations. -/
theorem run_map {C D K Y : Type*} (src : Driver A B L X) (dst : Driver C D K Y)
    (live : A → C) (out : B → D)
    (forward : ∀ a, dst.next (live a) = (src.next a).map (Sum.map live out))
    (n : Nat) (a : A) : dst.run n (live a) = (src.run n a).map out := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [run, forward]
    cases src.next a with
    | none => rfl
    | some u => cases u <;> first | rfl | exact ih _

end Silmaril.Proofs.SSA.ControlFlow.Driver
