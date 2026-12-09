module

public import Init

@[expose] public section

namespace Silmaril.Logic

universe u v w

/-- A Boolean checker for problem-indexed evidence. Acceptance proves the
judgment for the input problem. Rejection gives no semantic conclusion. -/
structure SoundChecker {Problem : Type u} (Valid : Problem → Prop)
    (Evidence : Problem → Type v) where
  check : (p : Problem) → Evidence p → Bool
  sound {p : Problem} {e : Evidence p} : check p e = true → Valid p

namespace SoundChecker

variable {Problem : Type u} {Valid Other : Problem → Prop} {Evidence : Problem → Type v}

/-- Run the checker and package the proven judgment when it accepts. -/
def certify (checker : SoundChecker Valid Evidence) (p : Problem) (e : Evidence p) :
    Option (PLift (Valid p)) :=
  if h : checker.check p e = true then some ⟨checker.sound h⟩ else none

/-- Use the same check to prove a judgment implied by the original one. -/
def mapSound (checker : SoundChecker Valid Evidence) (implies : ∀ p, Valid p → Other p) :
    SoundChecker Other Evidence where
  check := checker.check
  sound {p e} h := implies p (checker.sound (e := e) h)

/-- Check a problem of either kind with the checker for that kind. The evidence type is
chosen by the same case split, so each side keeps its own certificate format. -/
def sum {Left : Type u} {Right : Type v} {LeftValid : Left → Prop} {RightValid : Right → Prop}
    {LeftEvidence : Left → Type w} {RightEvidence : Right → Type w}
    (left : SoundChecker LeftValid LeftEvidence) (right : SoundChecker RightValid RightEvidence) :
    SoundChecker (Sum.elim LeftValid RightValid) (Sum.elim LeftEvidence RightEvidence) where
  check
    | .inl p, e => left.check p e
    | .inr q, e => right.check q e
  sound {p e} h := by
    cases p with
    | inl p => exact left.sound h
    | inr q => exact right.sound h

end SoundChecker

end Silmaril.Logic
