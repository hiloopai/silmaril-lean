module

public import Init

@[expose] public section

namespace Silmaril.Logic

universe u v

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

end SoundChecker

end Silmaril.Logic
