module

public import Silmaril.Calculi.Forth.ToSSA.Effectful.Examples.Defs
public import Silmaril.Calculi.Forth.ToSSA.Effectful.Kleisli
public import Silmaril.Calculi.Forth.ToSSA.Effectful.RoundTrip
import Silmaril.Proofs.Calculi.Forth.ToSSA.EffectfulExamples
meta import Silmaril.Calculi.Forth.ToSSA.Effectful.Examples.Defs

/-! # State updates, faulting stores and missing replies on the compiled path -/

public section
namespace Silmaril.Calculi.Forth.ToSSA.Effectful.Examples

open Effects Typed.Examples Isotope Elgot

variable {m : Type → Type} [Monad m] [LawfulMonad m] (gate : Nat → m Bool)

theorem metered_encodes : Encodes Prod.mk (raw gate) (Premonoidal.Concrete.handler (metered gate)) :=
  Proofs.metered_encodes gate

/-- One contract suffices even if the gate permits several replies. -/
theorem compiled_iff (O : Support m) (b : Bool) (w : Nat) (r : Reply Cell Nat) :
    Exec (.ofMachine machine) (O.spec (raw gate)) (.start twice.erase [.inl b] w) r ↔
      O.returns (compiled gate b w) (observe Prod.mk r) :=
  full_exec_iff (rules := .ofMachine machine) (pure .unit) twice (metered_encodes gate)
    (assignment_compatible _ (metered gate) _) (argument b) w O r

theorem compiled_tree [Iterate m] [LawfulElgotMonad m] (b : Bool) (w : Nat) :
    compiled gate b w = observe Prod.mk <$> ITree.Interpret.fold (Denotation.eventHandler (raw gate))
      (Denotation.tree (.ofMachine machine) (.start twice.erase [.inl b] w)) :=
  fold_tree_agreement (rules := .ofMachine machine) (pure .unit) twice (metered_encodes gate)
    (assignment_compatible _ (metered gate) _) (argument b) w

open scoped Elgot.Nondet in
/-- Let the gate offer any set of replies. The reverse compiler propagates
the observed fault as an exception, or jumps with the successful stack. -/
theorem lowered_choices (offer : Nat → SetM Bool) (b : Bool) (w : Nat)
    (xs : List (Control.Cell Cell)) (z : Except Failure (Reply (Control.Cell Cell) Nat)) :
    let op := assignment machine.test (metered offer) (pure .unit)
    z ∈ₘ (Denotation.code Control.rules (Control.Denotation.minimal (fun _ => .unit) op)
      (roundTrip twice) ⟨.val (pack [.inl b]) :: xs, w⟩).run ↔
        ∃ r, Exec (.ofMachine machine) (Denotation.support.spec (raw offer))
          (.start twice.erase [.inl b] w) r ∧ (observe Prod.mk r).map (exitZero xs) = z :=
  roundTrip_returns_iff (rules := .ofMachine machine) twice (metered_encodes offer)
    (assignment_compatible _ (metered offer) (pure .unit)) (argument b) w _ xs Denotation.support z

/-- Except at the last credit, the optional handler is the one from
the typed Forth examples. -/
theorem credit_rule (p : Unit) (st : Store Cell Nat) :
    raw credit p st = if st.world = 1 then some (abort p st) else meter p st := by
  obtain ⟨_, _ | _ | _⟩ := st <;> rfl

#guard compiled credit true 3 = some (.ok (pack [.inr 7, .inr 7, .inr 7], 1))
#guard compiled credit false 4 = some (.ok (pack [.inr 9, .inr 9, .inr 9], 2))

-- A successful duplication spends one of two credits. The second
-- primitive faults and specifies a new stack and world.
example : compiled credit true 2 = some (.error (.invalidOperand, ⟨[], 2⟩)) := rfl
example : compiled credit false 1 = some (.error (.invalidOperand, ⟨[], 2⟩)) := rfl
example : compiled credit true 0 = none := rfl

-- Both primitive replies are possible. A first-step fault skips the
-- second gate, so there are three results, with distinct final worlds.
#guard compiled (fun _ => [true, false]) false 3 =
  [.ok (pack [.inr 9, .inr 9, .inr 9], 1),
   .error (.invalidOperand, ⟨[], 3⟩), .error (.invalidOperand, ⟨[], 4⟩)]

theorem no_reply (r : Reply Cell Nat) :
    ¬ Exec (.ofMachine machine) (Support.optional.spec (raw credit))
      (.start twice.erase [.inl true] 0) r := by
  rw [compiled_iff]
  intro h; cases h

/-- Blocking occurs precisely at zero credit. The tag and store returned
at credit one or two are observable terminal results. -/
theorem credit_blocks_iff (b : Bool) (w : Nat) :
    Denotation.MayBlock (Support.optional.spec (raw credit))
      (Denotation.tree (.ofMachine machine) (.start twice.erase [.inl b] w)) ↔ w = 0 :=
  (optional_blocks_iff (rules := .ofMachine machine) (pure .unit) twice (metered_encodes credit)
    (assignment_compatible _ (metered credit) (pure .unit)) (argument b) w).symm.trans
      (Proofs.compiled_none_iff b w)

end Silmaril.Calculi.Forth.ToSSA.Effectful.Examples
