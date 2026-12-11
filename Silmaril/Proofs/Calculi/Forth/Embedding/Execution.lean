module

public import Silmaril.Proofs.Calculi.Forth.Embedding.Dispatch
public import Silmaril.Calculi.Forth.Concrete.Thms

public section

namespace Silmaril.Calculi.Forth.Embedding.Proofs

variable {A N P : Type} [DecidableEq N] {M : Machine A N P} {T : Target A N P}
variable {c : State A N P} {o : Outcome A} {n : Nat}

private theorem stable {i j : Nat} (le : i ≤ j) (h : (T.run i c).terminal) :
    T.run j c = T.run i c := by
  obtain ⟨k, hk, hr⟩ := (Forsp.run_terminal_iff h).mpr (show T.run i c = _ from rfl)
  exact (Forsp.run_terminal_iff h).mp ⟨k, Nat.le_trans hk le, hr⟩

private def Agrees (T : Target A N P) : Option (Outcome A) → Result A N P → Prop
  | none, r => ¬r.terminal
  | some o, r => T.Represents o r

/-- Align arbitrary source budgets with target budgets. When the source halts
early, an unused suffix of the budget may also be added to the target. -/
private theorem align (h : T.Implements M) (n : Nat) (c : State A N P) :
    ∃ k, n ≤ k ∧ k ≤ 5 * n ∧ Agrees T (M.run n c) (T.run k c) := by
  induction n generalizing c with
  | zero => exact ⟨0, by decide, by decide, fun h => h⟩
  | succ n ih =>
    obtain ⟨i, hi, hi', r, hr, hm⟩ := dispatch h c
    cases e : M.step c <;> rw [e] at hm
    · rename_i d
      cases hm
      obtain ⟨j, hj, hj', hjc⟩ := ih d
      refine ⟨i + j, by omega, by omega, ?_⟩
      rw [Machine.run, e, Target.run, Forsp.run_add, Forsp.run_more_iff.mp hr]
      exact hjc
    · cases hm with
      | halt ho =>
        refine ⟨i + n, by omega, by omega, ?_⟩
        have hk : T.run (i + n) c = r :=
          (Forsp.run_terminal_iff (terminal ho)).mp ⟨i, by omega, hr⟩
        rw [Machine.run, e, hk]
        exact ho

theorem forward (h : T.Implements M) (hn : M.run n c = some o) :
    T.Represents o (T.run (5 * n) c) := by
  obtain ⟨k, _, hk, ha⟩ := align h n c
  rw [hn] at ha
  rw [stable hk (terminal ha)]
  exact ha

theorem backward (h : T.Implements M) (ht : (T.run n c).terminal) :
    ∃ o, M.run n c = some o ∧ T.Represents o (T.run n c) := by
  obtain ⟨k, hk, _, ha⟩ := align h n c
  rw [stable hk ht] at ha
  cases hs : M.run n c <;> rw [hs] at ha
  · exact (ha ht).elim
  · exact ⟨_, rfl, ha⟩

theorem evalIff (h : T.Implements M) :
    Eval M c o ↔ ∃ k r, Forsp.Runs rules (Forsp.graph T.handler) k (T.config c) r ∧
      T.Represents o r := by
  constructor
  · intro he
    obtain ⟨n, hn⟩ := eval_iff_run.mp he
    have rep := forward h hn
    obtain ⟨k, _, hr⟩ := (Forsp.run_terminal_iff (terminal rep)).mpr
      (show T.run (5 * n) c = _ from rfl)
    exact ⟨k, _, hr, rep⟩
  · rintro ⟨k, r, hr, rep⟩
    have he : T.run k c = r := (Forsp.run_terminal_iff (terminal rep)).mp ⟨k, .refl, hr⟩
    obtain ⟨o', ho, rep'⟩ := backward h (he.symm ▸ terminal rep)
    exact unique (he ▸ rep') rep ▸ run_sound ho

theorem successIff (h : T.Implements M) (s : List A) :
    Eval M c (.ok s) ↔ ∃ n, T.run n c = .done (T.store s) := by
  constructor
  · intro e
    obtain ⟨n, hn⟩ := eval_iff_run.mp e
    have hr := forward h hn
    generalize he : T.run (5 * n) c = r at hr
    cases hr
    exact ⟨5 * n, he⟩
  · rintro ⟨n, hn⟩
    have hr : T.Represents (.ok s) (T.run n c) := hn.symm ▸ .ok s
    obtain ⟨o, ho, rep⟩ := backward h (terminal hr)
    exact unique rep hr ▸ run_sound ho

theorem divergesIff (h : T.Implements M) :
    Forsp.Diverges rules (Forsp.graph T.handler) (T.config c) ↔ ∀ n, M.run n c = none := by
  rw [Forsp.diverges_iff]
  constructor
  · intro hd n
    cases hs : M.run n c with
    | none => rfl
    | some o =>
      obtain ⟨d, he⟩ := hd (5 * n)
      have ht := terminal (forward h hs)
      rw [Target.run, he] at ht
      exact ht.elim
  · intro hs n
    have ht : ¬ (T.run n c).terminal := by
      intro e
      obtain ⟨o, ho, _⟩ := backward h e
      rw [hs] at ho
      cases ho
    cases hr : T.run n c with
    | more d => exact ⟨d, hr⟩
    | done _ | error _ _ => simp [hr, Forsp.Result.terminal] at ht

theorem selfCall (h : T.Implements M) {x : N} (hx : M.dict x = some [.call x])
    (s : List A) (rest : Code A N P) (ks : List (Code A N P)) :
    Forsp.Diverges rules (Forsp.graph T.handler) (T.config ⟨.call x :: rest, s, ks⟩) := by
  apply (divergesIff h).mpr
  intro n
  induction n generalizing rest ks with
  | zero => rfl
  | succ n ih => simpa [Machine.run, Machine.step, hx] using ih [] (rest :: ks)

private theorem answered {s : List A} (hs : Target.answer (T.run n c) = some s) :
    (T.run n c).terminal := by
  cases e : T.run n c with
  | more _ => simp [e, Target.answer] at hs
  | done _ | error _ _ => trivial

theorem answerStable {m : Nat} {s : List A} (le : n ≤ m)
    (hs : Target.answer (T.run n c) = some s) : Target.answer (T.run m c) = some s := by
  rw [stable le (answered hs)]
  exact hs

theorem answerBackward (h : T.Implements M) {s : List A}
    (hs : Target.answer (T.run n c) = some s) : M.run n c = some (.ok s) := by
  obtain ⟨o, ho, rep⟩ := backward h (answered hs)
  rw [readAnswer rep] at hs
  cases o <;> cases hs
  exact ho

end Silmaril.Calculi.Forth.Embedding.Proofs
