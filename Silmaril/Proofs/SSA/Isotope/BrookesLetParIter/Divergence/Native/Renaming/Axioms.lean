module

import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Native.Renaming.Thms
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command
open Silmaril
open Silmaril.Isotope
open Silmaril.Isotope.BrookesLetParIter
open Silmaril.Isotope.BrookesLetParIter.Divergence
open Silmaril.Isotope.BrookesLetParIter.Divergence.Native
open Silmaril.Isotope.LetIter.ProofRelevant.LocallyNameless (HasType)

private def castBody :
    HasType Instr (Ctx.nil : Ctx Unit SCType) (.snoc .nil word) (.inl (.bv 0)) (coprod word word) :=
  .sub (.inl (.sub .bv (.refl word))) (.coprod (.refl word) (.refl word))

private theorem castBody_underBinder (inserted : Nat) :
    (fun wordValue : Nat =>
      lowerNative (castBody.underBinder (X := word)) PUnit.unit ((PUnit.unit, inserted), wordValue)) =
    (fun wordValue : Nat => lowerNative castBody PUnit.unit (PUnit.unit, wordValue)) := by
  funext wordValue
  exact lowerNative_underBinder (X := word) castBody PUnit.unit PUnit.unit inserted wordValue

run_cmd do
  for decl in [``lowerNative_rename, ``lowerNative_lift, ``lowerNative_underBinder,
      ``lowerNative_underTwoBinders, ``lowerNative_newest, ``lowerNative_previous,
      ``castBody_underBinder] do
    let axioms ← collectAxioms decl
    for axiomName in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains axiomName do
        throwError "{decl} transitively uses {axiomName}"
    logInfo m!"'{decl}' depends on axioms: {axioms.toList}"
