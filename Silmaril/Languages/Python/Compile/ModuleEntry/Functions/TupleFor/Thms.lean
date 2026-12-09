module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleFor.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleFor

theorem check_sound {scope : Source.Scope} {depth : Nat} {source : List Source.Stmt}
    (admitted : (check scope depth source).isSome) :
    Checked scope depth source ((check scope depth source).get admitted).val :=
  ((check scope depth source).get admitted).property

theorem Test.eval_both_false {scope : Source.Scope} {value error : Type}
    (read : Operand scope → Except error value) (truth : value → Bool) (integer : value → Option Int)
    (text : value → Option Core.Text) (unsupported : error) (left right : Test scope)
    (stopped : left.eval read truth integer text unsupported = .ok false) :
    (Test.both left right).eval read truth integer text unsupported = .ok false := by
  rw [Test.eval, stopped]
  rfl

theorem Test.eval_either_true {scope : Source.Scope} {value error : Type}
    (read : Operand scope → Except error value) (truth : value → Bool) (integer : value → Option Int)
    (text : value → Option Core.Text) (unsupported : error) (left right : Test scope)
    (stopped : left.eval read truth integer text unsupported = .ok true) :
    (Test.either left right).eval read truth integer text unsupported = .ok true := by
  rw [Test.eval, stopped]
  rfl

/-- The live lookup takes priority over classification of its result. -/
theorem Test.eval_text_readError {scope : Source.Scope} {value error : Type} {name : String}
    (reference : GlobalReference scope name) (literal : Core.Text)
    (read : Operand scope → Except error value) (truth : value → Bool) (integer : value → Option Int)
    (text : value → Option Core.Text) (unsupported failure : error)
    (lookup : read (.read name reference) = .error failure) :
    (Test.textEqual name reference literal).eval read truth integer text unsupported = .error failure := by
  rw [Test.eval, lookup]
  rfl

/-- Bounded stock text compares exactly, including surrogate code points. -/
theorem Test.eval_text_exact {scope : Source.Scope} {value error : Type} {name : String}
    (reference : GlobalReference scope name) (literal reached : Core.Text)
    (read : Operand scope → Except error value) (truth : value → Bool) (integer : value → Option Int)
    (text : value → Option Core.Text) (unsupported : error) (actual : value)
    (lookup : read (.read name reference) = .ok actual) (project : text actual = some reached)
    (bound : reached.points.length ≤ 128) :
    (Test.textEqual name reference literal).eval read truth integer text unsupported =
      .ok (decide (reached = literal)) := by
  simp only [Test.eval, lookup, bind, Except.bind, project, bound, ite_true]
  rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleFor
