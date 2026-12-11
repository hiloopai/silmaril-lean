module

public import Silmaril.Calculi.Forth.Defs

public section

namespace Silmaril.Calculi.Forth.Proofs

variable {A N P : Type} {M : Machine A N P} {c : State A N P} {r : Outcome A}

theorem sound {n : Nat} (h : M.run n c = some r) : Eval M c r := by
  induction n generalizing c with
  | zero => cases h
  | succ n ih =>
    cases hs : M.step c with
    | halt t =>
      simp [Machine.run, hs] at h
      exact .halt (h ▸ hs)
    | more d =>
      exact .more hs (ih (by simpa [Machine.run, hs] using h))

theorem stable {n m : Nat} (h : M.run n c = some r) (hle : n ≤ m) :
    M.run m c = some r := by
  induction n generalizing m c with
  | zero => cases h
  | succ n ih =>
    cases m with
    | zero => cases hle
    | succ m =>
      cases hs : M.step c <;> simp only [Machine.run, hs] at h ⊢
      · exact ih h (Nat.le_of_succ_le_succ hle)
      · exact h

theorem complete (h : Eval M c r) : ∃ n, M.run n c = some r := by
  induction h with
  | halt hs => exact ⟨1, by simp [Machine.run, hs]⟩
  | more hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simp [Machine.run, hs, hn]⟩

theorem deterministic {t : Outcome A} (h : Eval M c r) (g : Eval M c t) : r = t := by
  obtain ⟨n, hn⟩ := complete h
  obtain ⟨m, hm⟩ := complete g
  exact Option.some.inj ((stable hn (Nat.le_max_left n m)).symm.trans
    (stable hm (Nat.le_max_right n m)))

variable {d : Dictionary A N P}

private theorem stepExtends (h : ∀ n b, M.dict n = some b → d n = some b)
    (hc : M.step c ≠ .halt (.error .unknown)) :
    { M with dict := d }.step c = M.step c := by
  rcases c with ⟨ws, s, ks⟩
  cases ws with
  | nil => cases ks <;> rfl
  | cons w ws =>
    cases w with
    | lit _ | prim _ => rfl
    | branch _ _ => cases s <;> rfl
    | call n =>
      cases he : M.dict n with
      | none => simp [Machine.step, he] at hc
      | some b => simp [Machine.step, he, h n b he]

theorem runExtends (h : ∀ n b, M.dict n = some b → d n = some b)
    {k : Nat} {s : List A} (hr : M.run k c = some (.ok s)) :
    { M with dict := d }.run k c = some (.ok s) := by
  induction k generalizing c with
  | zero => cases hr
  | succ k ih =>
    have hc : M.step c ≠ .halt (.error .unknown) := by
      intro e; simp [Machine.run, e] at hr
    rw [Machine.run, stepExtends h hc]
    cases hs : M.step c <;> simp only [Machine.run, hs] at hr
    · exact ih hr
    · exact hr

theorem stackMap {A B : Type} (a : A → B) (op : StackOp) (s : List A) :
    op.apply (s.map a) = (op.apply s).map (List.map a) := by
  rcases s with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> cases op <;> rfl

end Silmaril.Calculi.Forth.Proofs
