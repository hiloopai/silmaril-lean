module

public import Silmaril.Calculi.Forth.Variants.Defs
public import Silmaril.Calculi.Forth.Maps.Thms
public import Silmaril.Calculi.Forth.Implementations.Thms
import Silmaril.Proofs.Calculi.Forth.Variants.Arithmetic

/-! # Fixed-width Forth as a quotient of a modular integer presentation -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants

open CategoryTheory

namespace Program

variable {A B P Q : Type} (p : Program A P) (a : A → B) (op : P → Q)

def alphabetMap : (⟨A, Nat, P⟩ : Alphabet) ⟶ ⟨B, Nat, Q⟩ := ⟨a, id, op⟩

theorem translate_eq : translate a op = Alphabet.mapWord (alphabetMap a op) := by
  funext w
  cases w <;> rfl

/-- Includes missing addresses and first-binding shadowing. -/
theorem dict_map (n : Nat) :
    (p.map a op).dict n = (p.dict n).map (Alphabet.mapCode (alphabetMap a op)) := by
  unfold map dict
  rw [translate_eq]
  exact Proofs.lookupMap _ _ _

theorem start_map (s : List A) :
    (p.map a op).start (s.map a) = Alphabet.mapState (alphabetMap a op) (p.start s) := by
  unfold map
  rw [translate_eq]
  rfl

end Program

namespace Signed

variable (w : Nat) (p : Concrete.Program)

theorem apply_modular (op : Concrete.Prim) (s : List Int) :
    apply op (s.map (BitVec.ofInt w)) =
      (op.apply (operands w op s)).map (List.map (BitVec.ofInt w)) :=
  Proofs.applyModular w op s

def source : Presentation := ⟨⟨Int, Nat, Concrete.Prim⟩, modular w p⟩

def target : Presentation := ⟨⟨BitVec w, Nat, Concrete.Prim⟩, machine (compile w p)⟩

/-- Strict, generally many-to-one map. Applies to all states and saved frames. -/
def reduction : source w p ⟶ target w p where
  map := Program.alphabetMap (BitVec.ofInt w) id
  dict n := (Program.ofConcrete p).dict_map _ _ n
  prim op s := apply_modular w op s
  test a := congrArg (· != 0) (BitVec.toInt_ofInt a)

theorem run_modular (n : Nat) (s : List Int) :
    run w p n s = ((modular w p).run n ⟨p.main, s, []⟩).map
      (Except.map (List.map (BitVec.ofInt w))) := by
  dsimp only [run, compile]
  rw [Program.start_map]
  exact Presentation.run_map (reduction w p) ((Program.ofConcrete p).start s) n

/-- Finite abstract evaluation is both necessary and sufficient, also on faults. -/
theorem eval_modular_iff (s : List Int) (t : Outcome (BitVec w)) :
    Eval (machine (compile w p)) ((compile w p).start (s.map (BitVec.ofInt w))) t ↔
      ∃ r, Eval (modular w p) ⟨p.main, s, []⟩ r ∧ r.map (List.map (BitVec.ofInt w)) = t := by
  unfold compile
  rw [Program.start_map]
  exact Presentation.eval_map_iff (reduction w p) ((Program.ofConcrete p).start s) t

/-- The success-only resource approximations commute at every budget. -/
theorem approx_modular (n : Nat) (s : List Int) :
    ((machine (compile w p)).approx n).run ((compile w p).start (s.map (BitVec.ofInt w))) =
      (((modular w p).approx n).run ⟨p.main, s, []⟩).map (List.map (BitVec.ofInt w)) := by
  change (run w p n s).bind Except.toOption = _
  simp only [run_modular, Machine.approx]
  rcases (modular w p).run n ⟨p.main, s, []⟩ with _ | (_ | _) <;> rfl

/-- A path-local criterion for agreement with the original, unbounded program.
The terminal stack is compared modulo the width. -/
theorem run_of_safe (n : Nat) (s : List Int) (h : safe w p n ⟨p.main, s, []⟩) :
    run w p n s = (p.run n s).map (Except.map (List.map (BitVec.ofInt w))) := by
  rw [run_modular, Proofs.runSafe w p n _ h]
  rfl

end Signed
end Silmaril.Calculi.Forth.Variants
