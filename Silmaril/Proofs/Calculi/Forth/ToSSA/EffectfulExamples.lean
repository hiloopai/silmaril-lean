module

public import Silmaril.Calculi.Forth.ToSSA.Effectful.Examples.Defs

public section
namespace Silmaril.Calculi.Forth.ToSSA.Effectful.Examples.Proofs

open Typed Typed.Examples Premonoidal

theorem metered_encodes {m : Type → Type} [Monad m] [LawfulMonad m] (gate : Nat → m Bool) :
    Encodes Prod.mk (raw gate) (Concrete.handler (metered gate)) := by
  rintro p i o ⟨_, ⟨t, rfl⟩, s, rfl, rfl⟩ xs w
  change Stack spec (t :: s) at xs
  rw [← Data.cons_pop xs]
  apply ExceptT.ext
  simp only [raw, Concrete.handler, StateT.run_map, ExceptT.run_map, ExceptT.run_mk, ← comp_map]
  simp only [StateT.run, metered, ExceptT.run_mk, ← comp_map]
  apply congrArg (fun f => f <$> gate w)
  funext b
  cases b <;> rfl

theorem compiled_none_iff (b : Bool) (w : Nat) : compiled credit b w = none ↔ w = 0 := by
  rcases w with _ | _ | _ | w <;> cases b <;> constructor <;> intro eq <;> first | rfl | cases eq

end Silmaril.Calculi.Forth.ToSSA.Effectful.Examples.Proofs
