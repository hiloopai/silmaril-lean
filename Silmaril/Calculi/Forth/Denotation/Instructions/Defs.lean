module

public import Silmaril.Calculi.Forth.Effects.Defs

/-! # Forth instructions in an ordinary monad -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Denotation

open Effects

universe v
variable {A N P W : Type} {m : Type → Type v} [Monad m]

/-- Sequence on success. A fault skips the suffix and retains its own store. -/
def after (k : Store A W → m (Reply A W)) : Reply A W → m (Reply A W)
  | .ok st => k st
  | .error e st => pure (.error e st)

variable (test : A → Bool) (h : HandlerM m A P W) (call : HandlerM m A N W)

/-- Interpret a single instruction given the meanings of names and primitives.
Branching tests and consumes the flag before calling the selected name. -/
def instruction : Word A N P → Store A W → m (Reply A W)
  | .lit a, st => pure (.ok { st with stack := a :: st.stack })
  | .call n, st => call n st
  | .prim p, st => h p st
  | .branch _ _, ⟨[], w⟩ => pure (.error .underflow ⟨[], w⟩)
  | .branch y n, ⟨a :: s, w⟩ => call (if test a then y else n) ⟨s, w⟩

/-- Structural fold. The supplied call interpretation resolves all dictionary
dependencies, so the fold itself needs no iteration operator. -/
def block : Code A N P → Store A W → m (Reply A W)
  | [], st => pure (.ok st)
  | word :: ws, st => instruction test h call word st >>= after (block ws)

end Silmaril.Calculi.Forth.Denotation
