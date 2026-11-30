module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.NativeFeedback.Unfold.Thms

namespace Silmaril.Isotope.BrookesLetParIter.Divergence.Native.UnfoldRegression

open LetIter.ProofRelevant.LocallyNameless (HasType)
open Silmaril.Semantics.Brookes (Trace)
open Silmaril.Semantics.Brookes.Divergence

private abbrev Γ : Ctx Unit SCType := .nil
private abbrev β : BoundCtx SCType 0 := .nil

private def seed : HasType Instr Γ β .unit Silmaril.unit := .unit

private def body : HasType Instr Γ (.snoc β Silmaril.unit)
    (.let₁ (.op (.load false) .unit) (.inr (.bv 0))) (coprod Silmaril.unit Silmaril.unit) :=
  .let₁ (.sub (.op .unit) (.unit word)) (.inr HasType.newest)

private def writer : Machine Store (Option Unit) Unit :=
  Machine.once (instruction (.store true) (42 : Nat))

private def ctx : ParallelContext Store Unit (Unit × Unit) :=
  .parLeft writer none .hole

/-- The proof applies with explicit subtyping in the repeated load body and
a shared-store writer as the parallel peer. -/
example (s : Store) (prefixes : Trace Store → Prop) :
    let p := lowerNative (.iter seed body) PUnit.unit PUnit.unit
    let q := lowerNative (.let₁ seed (.case body HasType.newest
      (.iter HasType.newest body.underBinder.underBinder))) PUnit.unit PUnit.unit
    (ctx.plug p.machine).Productive (ctx.start p.entry) s prefixes ↔
      (ctx.plug q.machine).Productive (ctx.start q.entry) s prefixes := by
  have compare := iterUnfold_parallelEquivalent seed body PUnit.unit PUnit.unit
  exact ⟨(compare.1 ctx).2.1 s prefixes, (compare.2 ctx).2.1 s prefixes⟩

end Silmaril.Isotope.BrookesLetParIter.Divergence.Native.UnfoldRegression
