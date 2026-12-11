module

public import Silmaril.Logic.Lem.Recursion.Spine.Mutual.Equations

/-! # Equations at the original keys after subsequent declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Mutual.Origin
open Core Elaboration
open Recursion.Clauses.Written (Meanings Assumptions)
variable {w v : World} {s : Scope} {t : Surface.Target} {bs : List Source.Binding}
  (o : Origin w s t bs) {T : TypeModel} {F : Fragment}
  (ι : Hom (w.frag.sum o.S.fragment) F) (N : Model F)

/-- Map both the globals on the left and the restored peer calls on the right. -/
def sides (i : Fin (names bs).length) :=
  let z := HigherOrder.Mutual.sides (o.code.bodies w.data w.lists) i
  (z.1.map ι, z.2.map ι)

theorem mapped :
    ClosedTargets (o.sides ι) N ↔
      ClosedTargets (HigherOrder.Mutual.sides (o.code.bodies w.data w.lists)) (N.reduct ι) := by
  rw [closedTargets_iff, closedTargets_iff]
  simp only [sides, Term.value, Term.eval_map]

private theorem split : N.reduct ι =
    ((N.reduct ι).reduct Hom.left).sum ((N.reduct ι).reduct Hom.right) := by
  funext sc c
  cases c <;> rfl

variable {m : Meanings o.lex s o.ps T} (h : Assumptions o.lex s o.ps ((N.reduct ι).reduct Hom.left) m)
include h in
theorem portable :
    ClosedTargets (o.sides ι) N ↔ o.Equations ((N.reduct ι).reduct Hom.left) m ((N.reduct ι).reduct Hom.right) :=
  (o.mapped ι N).trans ((Iff.of_eq (congrArg (ClosedTargets _) (split o ι N))).trans (o.targets_iff h _))

include h in
/-- The target equations force the entire table, even when the
interpretation of older symbols differs from the original runtime. -/
theorem assignment_iff :
    ClosedTargets (o.sides ι) N ↔ ((N.reduct ι).reduct Hom.right) = o.code.model ((N.reduct ι).reduct Hom.left) :=
  (o.portable ι N h).trans (o.unique h _)

/-- In particular these are the symbols identified by `named` in the
final linked world, independent of what is declared later. -/
theorem later (e : Extension (w.install o.batch) v) :
    letI := w.types
    ClosedTargets (o.sides e.hom) (v.runtimeAt e.types_eq) := by
  let _ := w.types
  exact (o.mapped e.hom _).mpr (e.runtime_reduct.symm ▸ o.installed.2)

end Silmaril.Logic.Lem.Recursion.Spine.Mutual.Origin
