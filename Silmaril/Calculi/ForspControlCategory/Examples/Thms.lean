module

public import Silmaril.Calculi.ForspControlCategory.Examples.Defs
meta import Silmaril.Calculi.ForspControlCategory.Examples.Defs
import Silmaril.Proofs.Calculi.ForspControlCategory.Examples

/-! # Routing, recursion and strict refinement -/

public section
namespace Silmaril.Calculi.ForspControlCategory.Examples

open CategoryTheory ForspControl
open Silmaril.Isotope.LambdaSSA.Semantics (Env)

variable {α W : Type} {rel : Spec α Bool W} {input : Env α} {instr : Instr α Bool W}

theorem bounded_split : Bounded input instr split 2 := Proofs.bounded_split
theorem bounded_finish : Bounded input instr finish 1 := Proofs.bounded_finish

/-- Equality of arrows for every model of the two instructions. -/
theorem pipeline (H : Exact rel input instr) :
    (compiler H).map (sourceArrow (bounded_split.link bounded_finish)) =
      targetArrow ((compile_realizes H bounded_split).seq (compile_realizes H bounded_finish)) := by
  rw [sourceArrow_link bounded_split bounded_finish, Functor.map_comp, compiler_map, compiler_map]
  exact (targetArrow_seq (compile_realizes H bounded_split) (compile_realizes H bounded_finish)).symm

/- Both code paths use the same ambient input, even though the native
linker introduces an extra variable into the handler's environment. -/
#guard execute (compile (link split finish)) 0 = some (transfer 0 (.inl .unit), 11)
#guard execute ((compile split).seq (compile finish)) 0 = some (transfer 0 (.inl .unit), 11)
#guard execute (compile (link split finish)) 8 =
  some (transfer 0 (.pair (.pair (.atom 7) (.atom 42)) (.atom 11)), 12)
#guard execute ((compile split).seq (compile finish)) 8 =
  some (transfer 0 (.pair (.pair (.atom 7) (.atom 42)) (.atom 11)), 12)

/-- A recursive CFG can never forge a successful return, at any world
or suffix and with any permitted instruction choices. -/
theorem spin_no_return (H : Exact rel input instr) (xs : Code α Bool) (s : W) (out : Store α Bool W) :
    ¬ ForspITree.Returns rel (ForspITree.code rules (.list (region 0 spin)) ⟨library, xs, s⟩) (.ok out) := by
  rw [itree_region_iff H]
  rintro ⟨_, _, _, h, _⟩
  exact Proofs.spin_no_eval h

/-- Ignoring the world would equate these two programs. -/
theorem target_strict :
    choices.profile.model.Sat (compileSentence Nat (.le (tick false) (tick true))) ∧
      ¬ choices.profile.model.Sat (compileSentence Nat (.eq (tick false) (tick true))) := by
  rw [Profile.satisfaction, Profile.satisfaction, Native.profile_native]
  exact Proofs.strict_refinement

/-- A non-injective signature morphism interprets both opcodes as the
second, nondeterministic instruction. The equation now holds. -/
theorem identified :
    (choices.profile.reduct (fun _ : Bool => true)).model.Sat
      (compileSentence Nat (.eq (tick false) (tick true))) := by
  rw [Profile.satisfaction]
  exact (choices.satisfaction (fun _ => true) (.eq (tick false) (tick true))).mp rfl

/-- Collapsing exit numbers can turn a false RTL equation into a true
Forsp equation. This example works in every model of the value algebra. -/
theorem numbering_matters (m : SSA.LambdaRTL.Model Unit Option α) :
    ¬ (RTL.profile m).model.Sat (RTL.translateGraph id (.eq (jump 0) (jump 1))) ∧
      (RTL.profile m).model.Sat (RTL.translateGraph (fun _ => 0) (.eq (jump 0) (jump 1))) := by
  refine ⟨?_, rfl⟩
  rw [RTL.graph_sat m id Function.injective_id]
  exact Proofs.distinct_exits m

end Silmaril.Calculi.ForspControlCategory.Examples
