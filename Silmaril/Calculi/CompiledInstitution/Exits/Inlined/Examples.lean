module

public import Silmaril.Calculi.CompiledInstitution.Exits.Inlined.Images
public import Silmaril.Calculi.CompiledInstitution.Exits.Examples
public import Silmaril.SSA.CalculusInstitution.Examples
import Silmaril.Proofs.Calculi.CompiledInstitution.Exits.Inlined.Examples

/-! The local and ambient compiler kernels really differ. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Exits.Inlined.Examples

open CalculusInstitution
open CalculusInstitution.Examples (bits collapse)

/-- Vary the link on instructions unused by the two jumps. -/
def imported (f : SigMap bits bits) : Sentence tree.language bits :=
  ⟨bits, f, Exits.Examples.chooseExit bits⟩

theorem different_links :
    (imported (SigMap.identity bits)).translate tree.classify.equation ≠
      (imported collapse).translate tree.classify.equation := by
  intro h
  have e : SigMap.identity bits = collapse := eq_of_heq (Sentence.mk.inj h).2.1
  cases congrArg (fun f : SigMap bits bits => f.pop false) e

theorem same_code :
    spell tree (imported (SigMap.identity bits)) = spell tree (imported collapse) := by
  simp only [spell, imported, relabel, Exits.Examples.chooseExit, Presentation.emit, record_map]
  simp [tree, Exits.Examples.jump, body, SSA.Rgn.tr, SSA.LTm.D, SSA.LTm.proj, SSA.Tm.substTop, SSA.Tm.subst₁,
    SSA.Tm.subst, SSA.Tm.up, SSA.Subst.cons, SigMap.tm, collapse, SigMap.ctx, SigMap.ty, Exits.Examples.pairOfExits]

theorem still_separated (M : Model bits) (f : SigMap bits bits) :
    ¬ test tree M (compile tree (imported f)) :=
  fun h => Exits.Examples.tree_separated (M.restrict f)
    ((tree.compile_iff _ _).mpr ((test_compile tree M _).mp h))

/-- Both sides jump to zero, returning the result of a named instruction. -/
def primitives : Equation tree.language bits :=
  ⟨([], [.base (), .unit]), .br .z (.pop false .unit), .br .z (.pop true .unit)⟩

theorem identified (M : Model bits) : test tree M (map tree collapse (compile tree primitives.native)) := by
  rw [← natural, test_compile]
  change (M.restrict collapse).interp.interpL (tree.nest primitives.lhs).tr =
    (M.restrict collapse).interp.interpL (tree.nest primitives.rhs).tr
  simp only [primitives, tree, id_eq, SSA.Rgn.tr, SSA.Interp.interpL, SSA.Interp.interpP]; rfl

theorem separated :
    ¬ test tree ⟨(), CalculusInstitution.Examples.bitInterp⟩ (compile tree primitives.native) := by
  erw [test_compile, tree.source.sat_native]
  exact Proofs.separated

end Silmaril.SSA.CompiledInstitution.Exits.Inlined.Examples
