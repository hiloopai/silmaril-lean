module

public import Silmaril.Calculi.ForspTypedCategory.File.Thms
public import Silmaril.Calculi.ForspTypedCategory.Examples.Thms
public import Silmaril.Calculi.ForspTypedCategory.Observation.Thms
import Silmaril.Calculi.ForspCheck.Examples

/-! # Lexical capture through file loading and the limits of extensional equality -/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory.Examples

open CategoryTheory ForspTyped Elgot
open Forsp.Reference (rules handler)

def source := "((2 *) $f (f f) $f 5 f) leftover"

def checked := ForspCheck.certificate source
  [([0], .thunk ForspTyped.Examples.one), ([2], .thunk ForspTyped.Examples.one)]

example : ForspCheck.Examples.number? checked.program.shape
    (semantics.map (File.arrow checked) ((), ())).2 = some 20 := by decide +kernel

theorem checked_run : ∃ st, ForspSyntax.runFile 100 source = .ok (.done st) ∧
    st.stack = [.data 20] := ⟨_, rfl, rfl⟩

theorem checked_stack : (File.output checked).store.stack = [.data 20] := by
  obtain ⟨st, hr, hs⟩ := checked_run
  have eq := (File.runFile_iff checked (.ok st)).mp ⟨100, hr⟩
  rw [← Except.ok.inj eq]; exact hs

example : (File.output checked).store.world.input = [.sym "leftover"] :=
  (transport_silent (File.arrow checked) (checked.program.erases.label 1) (File.initial checked)).1

theorem checked_tree : ForspITree.Returns (Forsp.graph handler)
    (ForspITree.denote rules (Forsp.Reference.start checked.body checked.input))
    (.ok (File.output checked).store) :=
  (File.tree_iff checked _).mpr ((File.runFile_iff checked _).mpr rfl)

universe u
variable (m : Type → Type u) [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

/-- Popping the result of the loaded higher-order file leaves an empty stack. -/
theorem checked_value :
    (ForspElgot.denoteValue rules (referenceHandler m) (Forsp.Reference.label checked.body 1).1).run.run
      (File.initial checked).store =
      pure (.ok (.data 20), { (File.output checked).store with stack := [] }) := by
  rw [reference_value m (File.arrow checked) (checked.program.erases.label 1)]
  change pure (ForspElgot.valueResult (.ok (File.output checked).store)) = _
  rw [ForspElgot.valueResult, checked_stack]; rfl

/-- Stop just before the second binding. Value extraction now returns
a closure that implements two doublings on every related argument. -/
theorem four_value (z : Realization start) :
    ∃ v, ForspTyped.Examples.unary.Rel (fun args => (args.1 * 2 * 2, ())) v ∧
      (ForspElgot.denoteValue rules (referenceHandler m) four.erase).run.run z.store =
        pure (.ok v, { (lift four z).store with stack := [] }) := by
  obtain ⟨v, _, hv, rfl, hr⟩ :=
    reference_value_cons m (B := captured) (a := ForspTyped.Examples.unary) (s := .nil) four (.refl _) z
  exact ⟨v, hv, hr⟩

theorem stack_equation (n : Int64) :
    (stackModel start number).Sat (.eq (eraseProgram (direct n)) (eraseProgram (viaPair n))) :=
  (equation_iff (direct n) (viaPair n) ⟨trivial, trivial⟩).mpr (fun _ => rfl)

/-- The two arrows have the same total function but distinct trees. -/
theorem different_trees (n : Int64) : trees.map (direct n) ≠ trees.map (viaPair n) :=
  fun h => different_outcomes n (partial_eq_of_trees_eq h (Forsp.graph handler))

theorem trees_do_not_factor :
    ¬ ∃ G : Extensional ⥤ KleisliCat Requests, forgetCode ⋙ G = trees := by
  rintro ⟨G, h⟩
  apply different_trees 0
  rw [← h]; exact congrArg G.map (same_function 0)

end Silmaril.Calculi.ForspTypedCategory.Examples
