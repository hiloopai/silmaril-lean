module

public import Silmaril.Calculi.Forth.Embedding.Defs
public import Silmaril.Calculi.Forth.Thms
public import Silmaril.Calculi.Forsp.Thms

public section

namespace Silmaril.Calculi.Forth.Embedding.Proofs

variable {A N P : Type} {T : Target A N P}

theorem unpackCells (s : List A) : unpack (N := N) (P := P) (cells s) = some s := by
  induction s with
  | nil => rfl
  | cons a s ih => change (unpack (cells s)).map (a :: ·) = _; rw [ih]; rfl

theorem encodeInj {u v : Code A N P} (h : encode u = encode v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons w _ => cases w <;> cases h
  | cons w ws ih =>
    cases v with
    | nil => cases w <;> cases h
    | cons v vs =>
      change emit w (encode ws) = emit v (encode vs) at h
      have split : w = v ∧ encode ws = encode vs := by
        cases w <;> cases v <;> simp_all [emit, call]
      rw [split.1, ih split.2]

theorem passive (ws : Code A N P) : (encode ws).isPassive = true := by
  cases ws with
  | nil => rfl
  | cons w _ => cases w <;> rfl

theorem envLookup [DecidableEq N] (T : Target A N P) (n : N) :
    Forsp.lookup (.name n) T.env = (lookup n T.entries).map encode := by
  unfold Target.env
  simp only [Forsp.lookup, reduceCtorEq, ↓reduceIte]
  induction T.entries with
  | nil => rfl
  | cons entry es ih =>
    rcases entry with ⟨k, body⟩
    by_cases e : n = k <;> simp [lookup, Forsp.lookup, e, ih]

theorem terminal {o : Outcome A} {r : Result A N P} (h : T.Represents o r) : r.terminal := by
  cases h <;> trivial

theorem readAnswer {o : Outcome A} {r : Result A N P} (h : T.Represents o r) :
    Target.answer r = o.toOption := by
  cases h <;> simp [Target.answer, Target.store, unpackCells, Except.toOption]

private def observe : Result A N P → Option (Outcome A)
  | .more _ => none
  | .done st => (unpack st.stack).map Except.ok
  | .error .underflow _ => some (.error .underflow)
  | .error (.primitive "invalid operand") _ => some (.error .invalidOperand)
  | .error _ _ => some (.error .unknown)

private theorem readBack {o : Outcome A} {r : Result A N P} (h : T.Represents o r) :
    observe r = some o := by
  cases h with
  | ok s => simp [observe, Target.store, unpackCells]
  | fail e _ => cases e <;> rfl
  | unbound _ _ => rfl

theorem unique {a b : Outcome A} {r : Result A N P}
    (h : T.Represents a r) (g : T.Represents b r) : a = b :=
  Option.some.inj ((readBack h).symm.trans (readBack g))

end Silmaril.Calculi.Forth.Embedding.Proofs
