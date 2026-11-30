module

public import Silmaril.Computability.BusyBeaver.Composition.Compiler.Defs
public import Silmaril.Computability.BusyBeaver.Thms
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Compile
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Indexing
import Silmaril.Proofs.Computability.BusyBeaver.Composition.Rounds

public section

namespace Silmaril.Computability.BusyBeaver

namespace Composition

variable {Q R A B : Type} [Inhabited Q] [Inhabited R] [Inhabited A] [Inhabited B]

/-- With one TM2 transition per round and one to stop, the common source budget is `rounds`. -/
theorem both_haltedBy (m : Machine Q A) (n : Machine R B) (rounds : Nat) :
    haltedBy .both m n (rounds + 1) ↔
      m.runFrom rounds Machine.initial = none ∧ n.runFrom rounds Machine.initial = none :=
  Proofs.both_haltedBy m n rounds

/-- The same deadline holds for OR, including when the other source runs forever. -/
theorem either_haltedBy (m : Machine Q A) (n : Machine R B) (rounds : Nat) :
    haltedBy .either m n (rounds + 1) ↔
      m.runFrom rounds Machine.initial = none ∨ n.runFrom rounds Machine.initial = none :=
  Proofs.either_haltedBy m n rounds

end Composition

namespace Composition.Compiler

/-- Indexing preserves the full configuration after each exact Busy Beaver prefix. -/
theorem indexed_runFrom {Q A : Type} [Inhabited Q] [Inhabited A]
    [DecidableEq Q] [DecidableEq A] (m : Machine Q A) (states : List Q) (symbols : List A)
    (closed : ∀ q a (i : Instruction Q A), q ∈ default :: states →
      m.transition q a = some i → i.target ∈ default :: states)
    (complete : ∀ a, a ∈ default :: symbols) (fuel : Nat)
    (c : Config (Fin (states.length + 1)) (Fin (symbols.length + 1))) :
    ((indexedMachine m states symbols).runFrom fuel c).map (decodeConfig states symbols) =
      m.runFrom fuel (decodeConfig states symbols c) :=
  Proofs.indexed_runFrom m states symbols closed complete fuel c

end Composition.Compiler

namespace Program

/-- Blank-run halting of the generated table agrees with TM0 starting on its marker. -/
theorem compose_tm0_dom (g : Gate) (p q : Program) :
    (p.compose g q).machine.haltTime.Dom ↔
      (Turing.TM0.eval (Composition.Compiler.tm0 g p.machine q.machine)
        [Composition.Compiler.marker]).Dom :=
  Composition.Compiler.Proofs.compose_tm0_dom g p q

/-- The indexed single-tape program preserves halting of the stack implementation. -/
theorem compose_tm2_dom (g : Gate) (p q : Program) :
    (p.compose g q).machine.haltTime.Dom ↔
      (Turing.TM2.eval (Composition.tm2 g p.machine q.machine) (false, false) []).Dom :=
  Composition.Compiler.Proofs.compose_tm2_dom g p q

/-- The single-tape AND program halts exactly when both source programs halt. -/
theorem haltAnd_dom (p q : Program) :
    (p.haltAnd q).machine.haltTime.Dom ↔ p.machine.haltTime.Dom ∧ q.machine.haltTime.Dom :=
  Composition.Compiler.Proofs.haltAnd_dom p q

/-- The single-tape OR program halts exactly when at least one source program halts. -/
theorem haltOr_dom (p q : Program) :
    (p.haltOr q).machine.haltTime.Dom ↔ p.machine.haltTime.Dom ∨ q.machine.haltTime.Dom :=
  Composition.Compiler.Proofs.haltOr_dom p q

/-- Two setup steps, at most two steps per successful TM0 transition, and one final
undefined attempt suffice on the indexed output table. -/
theorem compose_haltWithin_tm0 (g : Gate) (p q : Program) (steps : Nat)
    (h : Composition.Compiler.tm0HaltsIn g p.machine q.machine steps) :
    ∃ t, (p.compose g q).machine.haltWithin (2 * steps + 3) = some t :=
  Composition.Compiler.Proofs.compose_haltWithin_tm0 g p q steps h

end Program
end Silmaril.Computability.BusyBeaver
