module

public import Silmaril.Calculi.Forth.ToSSA.Effectful.Thms
public import Silmaril.Calculi.Forth.ToSSA.RoundTrip.Defs
public import Silmaril.Calculi.Forth.Control.Denotation.Agreement.Thms

/-! # Denotational round trip through both Forth and λSSA compilers -/

public section
namespace Silmaril.Calculi.Forth.ToSSA.Effectful

open Typed Effects Isotope Isotope.LambdaSSA.Semantics Elgot
open Control.Denotation (minimal tagged)

universe v
variable {A N P T W E : Type} {S : Spec A P T} {m : Type → Type v} [Monad m] [LawfulMonad m]
  [Iterate m] [LawfulElgotMonad m] {rules : Rules A N P} {ws : Code A N P} {i o : Shape T}

/-- An external exit at label zero carries the result above the caller's stack. -/
@[expose] def exitZero (xs : List (Control.Cell A)) (p : Value A × W) : Reply (Control.Cell A) W :=
  tagged xs ((0, p.1), p.2)

/-- The ambient environment and the λSSA fallback are immaterial
on the encoded input. All base effects and world updates are retained. -/
theorem roundTrip_eq {k : Typed.Handler S (StateT W m)} {instr} (bad : StateT W m (Value A))
    (f : Finite S rules.dict ws i o) (compat : Compatible rules.test k instr)
    (x : Stack S i) (w : W) (env : Env A) (xs : List (Control.Cell A)) :
    Denotation.code Control.rules (minimal env instr) (roundTrip f) ⟨.val (encode x) :: xs, w⟩ =
      exitZero xs <$> (execute bad instr (compile f) (encode x)).run w := by
  rw [roundTrip, Control.Denotation.entry_eq, Erasure.region, ToSSA.agreement _ f compat x _ rfl,
    execute_eq bad f compat, StateT.run_bind, bind_assoc]
  simp only [StateT.run_pure, pure_bind, Function.comp_apply, ← bind_pure_comp]; rfl

variable [Iterate (ExceptT E m)] [LawfulElgotMonad (ExceptT E m)]
  {report : Fault → Store A W → E} {h : HandlerM m A P W}
  {k : Typed.Handler S (StateT W (ExceptT E m))}
  {instr : Erasure.Primitive (StateT W (ExceptT E m)) (Op S) A}
  (f : Finite S rules.dict ws i o) (agree : Encodes report h k)
  (compat : Compatible rules.test k instr) (x : Stack S i) (w : W)
  (env : Env A) (xs : List (Control.Cell A))
include agree compat

/-- A successful packet is tagged at exit zero. A reported fault
propagates in the handler monad, outside the reverse machine's replies. -/
theorem roundTrip_code :
    (Denotation.code Control.rules (minimal env instr) (roundTrip f) ⟨.val (encode x) :: xs, w⟩).run =
      (fun r => (observe report r).map (exitZero xs)) <$> Denotation.code rules h ws ⟨x.val, w⟩ := by
  rw [roundTrip_eq (pure .unit) f compat, ExceptT.run_map, code_agreement _ f agree compat, ← comp_map]
  rfl

/-- Every possible round-trip result comes from a finite run of the
original open machine, and every such run contributes its observation. -/
theorem roundTrip_returns_iff (O : Support m) (z : Except E (Reply (Control.Cell A) W)) :
    O.returns (Denotation.code Control.rules (minimal env instr) (roundTrip f)
      ⟨.val (encode x) :: xs, w⟩).run z ↔
      ∃ r, Exec rules (O.spec h) (.start ws x.val w) r ∧ (observe report r).map (exitZero xs) = z := by
  rw [roundTrip_code f agree compat, f.code_eq_execute]
  simp only [← bind_pure_comp, O.bind_iff, O.pure_iff, f.execute_iff O h]

end Silmaril.Calculi.Forth.ToSSA.Effectful
