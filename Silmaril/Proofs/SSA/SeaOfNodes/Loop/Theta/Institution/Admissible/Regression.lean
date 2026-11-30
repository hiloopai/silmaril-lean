module

import Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible.Thms

namespace Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible

open CategoryTheory
open Diamond (Ty Val ValueSort dataPorts)
open RVSDG (Tuple)

private abbrev bit : ValueSort Unit := .data ()
private abbrev bitPort : Ty Unit := .value bit
private abbrev predicatePort : Ty Unit := .value .predicate

private inductive BaseOp : Diamond.Signature.{0, 0} Unit where
  | test : BaseOp [bit] .predicate
  | stop : BaseOp [bit] .predicate
  | clear : BaseOp [bit] bit
  | flip : BaseOp [bit] bit

private inductive ExtendedOp : Diamond.Signature.{0, 0} Unit where
  | isSet : ExtendedOp [bit] .predicate
  | alwaysFalse : ExtendedOp [bit] .predicate
  | reset : ExtendedOp [bit] bit
  | toggle : ExtendedOp [bit] bit
  | keep : ExtendedOp [bit] bit

private abbrev small : Diamond.Institution.Signature.{0, 0} Unit := ⟨BaseOp⟩
private abbrev large : Diamond.Institution.Signature.{0, 0} Unit := ⟨ExtendedOp⟩

private def extendDialect : small ⟶ large :=
  ⟨fun | .test => .isSet | .stop => .alwaysFalse | .clear => .reset | .flip => .toggle⟩

private def useKeep : small ⟶ large :=
  ⟨fun | .test => .isSet | .stop => .alwaysFalse | .clear => .keep | .flip => .toggle⟩

private def bitsModel : Diamond.Model.{0, 0, 0} large.op where
  value _ := Bool
  run
    | .isSet, .cons b .nil => ⟨b⟩
    | .alwaysFalse, .cons _ .nil => ⟨false⟩
    | .reset, .cons _ .nil => false
    | .toggle, .cons b .nil => !b
    | .keep, .cons b .nil => b

private def certifiedTarget : Model.{0, 0, 0} large where
  value := bitsModel.value
  run := (thetaRuntime bitsModel).run
  route _ _ _ _ := rfl
  readExit _ _ _ := rfl

-- The guard and feedback read the latch. The result producer reads the original
-- captured bit, through the stored header in the generated θ readback opcode.
private def loop (guard : BaseOp [bit] .predicate) : Loop.Institution.Program small [bit] bit where
  carried := [bit]
  entrySigs := []
  headerSigs := [[predicatePort], [bitPort], [bitPort]]
  graph :=
    { preheader := .nil
      header := .cons guard (.cons (.arg (.tail .head)) .nil)
        (.cons .clear (.cons (.arg (.tail .head)) .nil)
          (.cons .flip (.cons (.arg .head) .nil) .nil))
      phiInputs
        | .entry => .cons (.arg .head) .nil
        | .backedge => .cons (.output (1 : Fin 3) .head) .nil
      predicate := .output (0 : Fin 3) .head
      result := .output (2 : Fin 3) .head }

private def equation : Loop.Institution.Equation small :=
  ⟨[bit], bit, loop .test, loop .stop⟩

private def sentence : Loop.Institution.Sentence small := .equation equation

private abbrev resetModel := (certifiedTarget.reduct extendDialect).extract
private abbrev keepModel := (certifiedTarget.reduct useKeep).extract

private def bits (b : Bool) : Tuple (Val bitsModel.value) (dataPorts [bit]) := .cons b .nil

private theorem testReturns (b : Bool) : (loop .test).graph.Returns resetModel (bits b) (!b) := by
  cases b
  · exact ⟨0, .exit (by cbv)⟩
  · refine ⟨1, Graph.ReturnsAfter.backedge (g := (loop .test).graph) (m := resetModel)
      (input := bits true) (count := 0) (next := bits false) ?_ (.exit ?_)⟩ <;> cbv

private theorem stopReturns (b : Bool) : (loop .stop).graph.Returns resetModel (bits b) (!b) :=
  ⟨0, .exit (by cbv)⟩

private theorem nativeEquation : equation.Holds resetModel := by
  intro input
  cases input with
  | cons b tail =>
    cases tail
    have lhs := Part.eq_some_iff.mpr (((loop .test).graph.returns_iff_mem_denote _ _ _).mp (testReturns b))
    have rhs := Part.eq_some_iff.mpr (((loop .stop).graph.returns_iff_mem_denote _ _ _).mp (stopReturns b))
    exact lhs.trans rhs.symm

private theorem reindexedEquationHolds :
    ((translate sentence).map (signatureMap extendDialect)).Holds certifiedTarget.runtime :=
  (satisfaction_map extendDialect sentence certifiedTarget).mpr nativeEquation

private theorem keepNeverReturns (result : Bool) :
    ¬ (loop .test).graph.Returns keepModel (bits true) result :=
  (loop .test).graph.not_returns_of_backedge_invariant keepModel (bits true) result
    (· = bits true) rfl (fun old same => same.symm ▸ ⟨bits true, by cbv, rfl⟩)

-- Relabelling the same source opcode to the extension's extra operation
-- makes the test loop diverge on true, while the other loop returns false.
private theorem reindexedEquationFailsWithKeep :
    ¬ (translate (sentence.map useKeep)).Holds certifiedTarget.runtime := by
  rw [translate_map]
  intro holds
  have native := (satisfaction_map useKeep sentence certifiedTarget).mp holds
  have same := (equation.holds_iff_returns keepModel).mp native (bits true) false
  exact keepNeverReturns false (same.mpr ⟨0, .exit (by cbv)⟩)

end Silmaril.SSA.SeaOfNodes.Loop.Theta.Institution.Admissible
