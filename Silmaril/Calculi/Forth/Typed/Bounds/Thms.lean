module

public import Silmaril.Calculi.Forth.Typed.Bounds.Defs
public import Silmaril.Calculi.Forth.Typed.Open.Thms
import Silmaril.Proofs.Calculi.Forth.Typed.Bounds

/-! # Termination and safety of all paths of finite Forth programs -/

public section
namespace Silmaril.Calculi.Forth.Typed

open Effects Typed.Open

variable {A N P T W : Type} {S : Spec A P T} {Q : Policy A W}
variable {rules : Rules A N P} {rel : PrimSpec A P W} {i o : Shape T}
variable {n : Nat} {c : Config A N P W} {ws : Code A N P}

/-- Every path obeys the step bound, even for an infinitely branching
primitive relation. Unused dictionary entries are unconstrained. -/
theorem Finite.bounded (f : Finite S rules.dict ws i o) (hp : Preserves S Q rel)
    (s : Store A W) (hs : StoreOK S Q i s) :
    Bounded S Q rules rel o (f.cost + 1) (.start ws s.stack s.world) :=
  Proofs.bounded hp f s hs

/-- A blocked request can prevent a return, but does not diverge. -/
theorem Open.Bounded.not_diverges (hb : Bounded S Q rules rel o n c) : ¬ Diverges rules rel c := by
  intro h
  obtain ⟨_, hr⟩ := h.prefixes n
  exact Nat.lt_irrefl n (hb.1 _ _ hr).1

theorem Open.Bounded.exec (hb : Bounded S Q rules rel o n c) (he : Enabled S Q rel) :
    ∃ r, Exec rules rel c r := Proofs.reaches hb he

/-- Under the fault-free contract at least one successful result exists.
Every possible result has the output shape. -/
theorem Open.Bounded.succeeds (hb : Bounded S .safe rules rel o n c) (he : Enabled S .safe rel) :
    ∃ k ≤ n, ∃ s, Runs rules rel k c (.inl (.ok s)) ∧ Fits S o s.stack := by
  obtain ⟨r, k, hr⟩ := hb.exec he
  obtain ⟨le, ok⟩ := hb.2 _ _ hr
  cases r with
  | ok s => exact ⟨k, le, s, hr, ok.1⟩
  | error _ _ => exact ok.elim

/-- A concrete sufficient budget for the original evaluator. -/
theorem Finite.run_cost {M : Machine A N P} (f : Finite S M.dict ws i o) (hp : SafePrim S M)
    (x : Stack S i) :
    M.run (f.cost + 1) ⟨ws, x.val, []⟩ = some (.ok (f.denote M.test (safeHandler hp) x).val) :=
  Proofs.sufficient hp f x

end Silmaril.Calculi.Forth.Typed
