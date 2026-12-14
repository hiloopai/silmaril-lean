module

public import Silmaril.Calculi.Forth.ToSSA.Integer.Model
public import Silmaril.Calculi.Forth.ToSSA.Kleisli
import Silmaril.Proofs.Calculi.Forth.ToSSA.Integer

/-! # Agreement with the batch integer Forth interpreter -/

public section
namespace Silmaril.Calculi.Forth.ToSSA.Integer

open Typed Typed.Integer Isotope Isotope.LambdaSSA

variable {text : String} {i o : Shape Kind} {depth : Option Nat} {term : Tm (Op spec)}

/-- The same prefix implementation serves every dictionary. -/
theorem models (prog : Forth.Concrete.Program) :
    Models prog.machine (Premonoidal.Concrete.handler primitives) :=
  Proofs.integer_models prog

theorem expanded_agreement (c : Expanded text i) (x : Stack spec i) :
    execute (m := Id) .unit instructions (compile c.code) (encode x) = encode (c.denote x) :=
  Proofs.expanded_agreement c x

/-- Successful compilation supplies an exactly typed λSSA term. It
computes the unique successful outcome of the original text interpreter. -/
theorem compile_correct (hc : compile? text i depth = some (o, term)) (x : Stack spec i) :
    Tm.HasType [stackTy i] term (stackTy o) ∧
      ∃ y : Stack spec o, execute (m := Id) .unit instructions term (encode x) = encode y ∧
        run? text x.val i depth = some y.val ∧
        (∀ ys, (∃ n, Concrete.interpret text n x.val = .ok ys) ↔ ys = y.val) :=
  Proofs.compile_correct hc x

/-- No external typing or primitive premise is needed for a successful run. -/
theorem run_sound {xs ys : List Int} (h : run? text xs i depth = some ys) :
    ∃ n, Concrete.interpret text n xs = .ok ys :=
  Proofs.run_sound h

end Silmaril.Calculi.Forth.ToSSA.Integer
