module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Compiler
public import Silmaril.Logic.Milawa.Level1.Thms
public import Silmaril.Logic.Milawa.Level6.Context.Defs
import Silmaril.Proofs.Logic.Milawa.Level8.EqTrace.Compiler
import Silmaril.Proofs.Logic.Milawa.Level8.EqTrace.Inputs
import Silmaril.Proofs.Logic.Milawa.Level8.EqTrace.Recipe

public section

namespace Silmaril.Milawa.Level8.EqTrace

/-- Each input is checked at the primitive rule site that needs it. -/
theorem Recipe.witness_accepted {ctx : Context} {f : Formula} (recipe : Recipe f)
    (inputs : recipe.inputsOk ctx = true) : Level1.level.Accepts ctx recipe.appeal f :=
  Proofs.recipe_accepted recipe inputs

theorem compile_step_of_guard {box : Hypbox} {ends : Endpoints} {method : Method}
    {children : List Endpoints} (proofs : Children box children)
    (guard : stepGuard box method ends children = true) :
    ∃ recipe, compileStep box ends method proofs = some recipe :=
  Proofs.compile_step_of_guard proofs guard

theorem prepare_of_guard {ctx : Context} {box : Hypbox} {tree : Tree}
    (guard : sourceGuard ctx box tree = true) :
    ∃ recipe, prepare ctx box tree = some recipe :=
  Proofs.prepare_of_guard guard

theorem guard_has_box {ctx : Context} {box : Hypbox} {tree : Tree}
    (guard : sourceGuard ctx box tree = true) : box.formula.isSome = true :=
  Proofs.guard_has_box tree (Bool.and_eq_true_iff.mp guard).2

theorem Recipe.inputsOk_cast (ctx : Context) {f g : Formula} (eq : f = g) (recipe : Recipe f) :
    (cast (congrArg Recipe eq) recipe).inputsOk ctx = recipe.inputsOk ctx :=
  Proofs.cast_inputs ctx eq recipe

/-- Every selected recipe uses the live source facts and only terms whose
syntax and arities follow from the recursive EqTrace guard. -/
theorem compile_tree_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {box : Hypbox} {tree : Tree} (guard : sourceGuard ctx box tree = true)
    {recipe : Recipe (tree.ends.formula box)} (built : compileTree box tree = some recipe) :
    recipe.inputsOk ctx = true :=
  Proofs.compile_tree_inputs live guard built

theorem swap_relation_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {common : Option Formula} (mode : Bool) {a b : Term}
    (commonWF : ∀ f ∈ common.toList, f.wellFormed ctx.hasArity = true)
    (left : termAtbl ctx a = true) (right : termAtbl ctx b = true)
    {recipe : Recipe (under common (relation mode a b))} (checked : recipe.inputsOk ctx = true) :
    (swapRelation common mode a b recipe).inputsOk ctx = true :=
  Proofs.swap_relation_inputs live mode commonWF left right checked

theorem refute_relation_inputs {ctx : Context} (live : Level6.SourceContext ctx)
    {box : Hypbox} {tree : Tree} (guard : sourceGuard ctx box tree = true)
    {related : Recipe (tree.ends.formula box)} (checked : related.inputsOk ctx = true)
    {goal : Formula} {recipe : Recipe goal}
    (built : refuteRelation box tree.ends related = some ⟨goal, recipe⟩) :
    recipe.inputsOk ctx = true :=
  Proofs.refute_relation_inputs live guard checked built

theorem lower_of_prepared {ctx : Context} {box : Hypbox} {tree : Tree}
    {recipe : Recipe (tree.ends.formula box)} (compiled : prepare ctx box tree = some recipe)
    (inputs : recipe.inputsOk ctx = true) : lower ctx box tree = some recipe.appeal := by
  simp [lower, compiled, inputs]

/-- The typed source guard produces a specific Level 1 witness. Its only
additional inputs are the source fact memberships and primitive rule inputs
used by the recipe in the same context. -/
theorem witness_of_guard {ctx : Context} {box : Hypbox} {tree : Tree}
    (guard : sourceGuard ctx box tree = true) :
    ∃ recipe, prepare ctx box tree = some recipe ∧
      (recipe.inputsOk ctx = true →
        lower ctx box tree = some recipe.appeal ∧
        Level1.level.Accepts ctx recipe.appeal (tree.ends.formula box)) := by
  obtain ⟨recipe, compiled⟩ := prepare_of_guard guard
  exact ⟨recipe, compiled, fun inputs => ⟨lower_of_prepared compiled inputs, recipe.witness_accepted inputs⟩⟩

theorem lower_spec {ctx : Context} {box : Hypbox} {tree : Tree} {appeal : Level1.Appeal}
    (lowered : lower ctx box tree = some appeal) :
    sourceGuard ctx box tree = true ∧ Level1.level.Accepts ctx appeal (tree.ends.formula box) :=
  Proofs.lower_spec lowered

theorem derives_of_lower {ctx : Context} {box : Hypbox} {tree : Tree} {appeal : Level1.Appeal}
    (lowered : lower ctx box tree = some appeal) : Level1.Derives ctx (tree.ends.formula box) :=
  Level1.level_contract (lower_spec lowered).2

theorem refute_relation_of_guard {box : Hypbox} {ends : Endpoints} {goal : Formula}
    (p : Recipe (ends.formula box)) (contradiction : contradictionGuard ends = true)
    (formed : box.formula = some goal) :
    ∃ recipe, refuteRelation box ends p = some ⟨goal, recipe⟩ :=
  Proofs.refute_relation_of_guard p contradiction formed

theorem prepare_contradiction_of_guard {ctx : Context} {box : Hypbox} {tree : Tree}
    (guard : sourceGuard ctx box tree = true) (contradiction : contradictionGuard tree.ends = true) :
    ∃ (goal : Formula) (recipe : Recipe goal), box.formula = some goal ∧
      prepareContradiction ctx box tree = some ⟨goal, recipe⟩ :=
  Proofs.prepare_contradiction_of_guard guard contradiction

theorem lower_contradiction_of_prepared {ctx : Context} {box : Hypbox} {tree : Tree}
    {goal : Formula} {recipe : Recipe goal}
    (compiled : prepareContradiction ctx box tree = some ⟨goal, recipe⟩)
    (inputs : recipe.inputsOk ctx = true) :
    lowerContradiction ctx box tree = some recipe.appeal := by
  simp [lowerContradiction, compiled, inputs]

theorem contradiction_witness_of_guard {ctx : Context} {box : Hypbox} {tree : Tree}
    (guard : sourceGuard ctx box tree = true) (contradiction : contradictionGuard tree.ends = true) :
    ∃ (goal : Formula) (recipe : Recipe goal), box.formula = some goal ∧
      prepareContradiction ctx box tree = some ⟨goal, recipe⟩ ∧
      (recipe.inputsOk ctx = true →
        lowerContradiction ctx box tree = some recipe.appeal ∧
        Level1.level.Accepts ctx recipe.appeal goal) := by
  obtain ⟨goal, recipe, formula, compiled⟩ := prepare_contradiction_of_guard guard contradiction
  exact ⟨goal, recipe, formula, compiled, fun inputs =>
    ⟨lower_contradiction_of_prepared compiled inputs, recipe.witness_accepted inputs⟩⟩

theorem lower_contradiction_spec {ctx : Context} {box : Hypbox} {tree : Tree}
    {appeal : Level1.Appeal} (lowered : lowerContradiction ctx box tree = some appeal) :
    ∃ goal, box.formula = some goal ∧ Level1.level.Accepts ctx appeal goal :=
  Proofs.lower_contradiction_spec lowered

theorem derives_of_lower_contradiction {ctx : Context} {box : Hypbox} {tree : Tree}
    {appeal : Level1.Appeal} (lowered : lowerContradiction ctx box tree = some appeal) :
    ∃ goal, box.formula = some goal ∧ Level1.Derives ctx goal := by
  obtain ⟨goal, box_eq, checked⟩ := lower_contradiction_spec lowered
  exact ⟨goal, box_eq, Level1.level_contract checked⟩

end Silmaril.Milawa.Level8.EqTrace
