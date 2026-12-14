module

public import Silmaril.Calculi.Forth.Typed.Integer.Defs
public import Silmaril.Calculi.Forth.Typed.Check.Thms
import Silmaril.Proofs.Calculi.Forth.Typed.Integer

/-! # Guarantees for the original integer Forth text interpreter -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed.Integer

variable {text : String} {ds : Decls} {i : Shape Kind}

theorem primitive_safe (p : Concrete.Program) : SafePrim spec p.machine := Proofs.safe p

theorem Checked.dictionary (c : Checked text ds i) : DictTyped spec (signatures ds) c.program.machine.dict :=
  checker.validate_sound c.valid

/-- General checking admits recursion. At each budget the original
text interpreter times out or returns a stack of the inferred shape. -/
theorem Checked.safe (c : Checked text ds i) (x : Stack spec i) (n : Nat) :
    Concrete.interpret text n x.val = .timeout ∨
      ∃ ys, Concrete.interpret text n x.val = .ok ys ∧ Fits spec c.output ys :=
  Proofs.checked c x n

/-- Structural execution without machine fuel, after successful expansion. -/
def Expanded.denote (c : Expanded text i) : Stack spec i → Stack spec c.output :=
  c.code.denote c.program.machine.test (safeHandler (primitive_safe c.program))

theorem Expanded.total (c : Expanded text i) (x : Stack spec i) :
    ∃ n, ∀ fuel ≥ n, Concrete.interpret text fuel x.val = .ok (c.denote x).val :=
  (Proofs.expanded c x).1

theorem Expanded.safe (c : Expanded text i) (x : Stack spec i) (fuel : Nat) :
    Concrete.interpret text fuel x.val = .timeout ∨
      Concrete.interpret text fuel x.val = .ok (c.denote x).val :=
  (Proofs.expanded c x).2 fuel

theorem Expanded.interpret_iff (c : Expanded text i) (x : Stack spec i) (out : List Int) :
    (∃ fuel, Concrete.interpret text fuel x.val = .ok out) ↔ out = (c.denote x).val := by
  obtain ⟨n, hn⟩ := c.total x
  refine ⟨fun ⟨k, hk⟩ => ?_, fun eq => ⟨n, eq ▸ hn n (Nat.le_refl n)⟩⟩
  simpa [hk] using c.safe x k

/-- The projected output alone suffices as a check for safety. -/
theorem check_sound {o : Shape Kind} (h : (check text ds i).map Checked.output = some o)
    (x : Stack spec i) (fuel : Nat) :
    Concrete.interpret text fuel x.val = .timeout ∨
      ∃ ys, Concrete.interpret text fuel x.val = .ok ys ∧ Fits spec o ys := by
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact c.safe x fuel

theorem expand_sound {o : Shape Kind} {depth : Option Nat}
    (h : (expand text i depth).map Expanded.output = some o) (x : Stack spec i) :
    ∃ y : Stack spec o, (∃ n, ∀ fuel ≥ n, Concrete.interpret text fuel x.val = .ok y.val) ∧
      ∀ fuel, Concrete.interpret text fuel x.val = .timeout ∨ Concrete.interpret text fuel x.val = .ok y.val := by
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨c.denote x, c.total x, c.safe x⟩

end Silmaril.Calculi.Forth.Typed.Integer
