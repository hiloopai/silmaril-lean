module

public import Silmaril.Calculi.ForspTypedCategory.Effects.Thms
public import Silmaril.Calculi.ForspCheck.Thms

/-! # Checked files, including source labels and trailing input -/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory.File

open CategoryTheory ForspTyped Forsp.Reference Elgot

variable {text : String} {macros : ForspSyntax.Macros} (c : ForspCheck.CheckedFile text macros)

def arrow : Interface.empty ⟶ target Interface.empty c.program.code :=
  present c.program.code

theorem meaning : semantics.map (arrow c) ((), ()) = c.denote := rfl

def initial : Realization Interface.empty :=
  ⟨((), ()), (start c.body c.input).store, rfl, rfl⟩

/-- Use the loader's labels and initial world for this particular file. -/
noncomputable def output : Realization (target Interface.empty c.program.code) :=
  transport (arrow c) (c.program.erases.label 1) (initial c)

theorem output_point : (output c).point = c.denote := rfl

theorem runFile_iff (r : Outcome) :
    (∃ n, ForspSyntax.runFile n text macros = .ok (Partial.result r)) ↔
      r = .ok (output c).store := by
  simp only [ForspSyntax.runFile_of_readText c.source, Except.ok.injEq]
  exact Partial.executable.symm.trans (transport_iff (arrow c) (c.program.erases.label 1) (initial c) r)

theorem tree_iff (r : Outcome) :
    ForspITree.Returns (Forsp.graph handler) (ForspITree.denote rules (start c.body c.input)) r ↔
      ∃ n, ForspSyntax.runFile n text macros = .ok (Partial.result r) :=
  (tree_returns_iff (arrow c) (c.program.erases.label 1) (initial c) r).trans (runFile_iff c r).symm

universe u
variable (m : Type → Type u) [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

theorem elgot :
    ForspElgot.denoteConfig rules (referenceHandler m) (start c.body c.input) =
      pure (.ok (output c).store) :=
  reference_code m (arrow c) (c.program.erases.label 1) (initial c)

/-- If return is injective, equality to a pure outcome characterizes
exactly the finite terminal executions of the original file. -/
theorem elgot_iff (inj : Function.Injective (pure : Outcome → m Outcome)) (r : Outcome) :
    ForspElgot.denoteConfig rules (referenceHandler m) (start c.body c.input) = pure r ↔
      ∃ n, ForspSyntax.runFile n text macros = .ok (Partial.result r) :=
  (reference_code_iff m inj (arrow c) (c.program.erases.label 1) (initial c) r).trans (tree_iff c r)

end Silmaril.Calculi.ForspTypedCategory.File
