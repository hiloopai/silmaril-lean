module

import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Categorical.WeakTree.Thms
import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Semantic.FiniteExit.Thms

/-! # Ranked and finite-exit satisfaction under a type- and effect-changing weak-tree reduct -/

namespace Silmaril.Isotope.Institution.Acyclic.Captured.WeakTreeRegression

open CategoryTheory
open Silmaril.Elgot.ITree (Tree vis vis_bind)
open Silmaril.Logic.Institution (Inst)
open Silmaril.SSA.LambdaRTL.Quotient (semSetoid)
open LambdaSSA.Acyclic (FiniteExit)
open LambdaSSA.Acyclic.Positional.Capture (Table)
open LambdaSSA.Acyclic.Positional.Capture.WeakTree (rankedModel)
open LambdaSSA.Semantics.Interaction.Typed (AtomValues ModelTree typeModel)
open LambdaSSA.Semantics.Interaction.Typed.Ordered (Model)
open LetIter.ProofRelevant.Semantics.Categorical (typeJ)

private abbrev SortName := ULift.{1} Bool

private instance : AtomValues SortName := ⟨fun _ => ULift.{1} Unit⟩
attribute [local instance] typeModel

private abbrev Runtime := Sigma (AtomValues.carrier (κ := SortName))

private inductive Opcode
  | ping
  | pong

private instance : HasTy Opcode (Ty SortName) := ⟨fun _ => .unit, fun _ => .unit⟩
private instance : HasEff Opcode Bool := ⟨fun _ => true⟩
private instance : HasTy Bool (Ty SortName) := ⟨fun _ => .unit, fun _ => .unit⟩
private instance : HasEff Bool Unit := ⟨fun _ => ()⟩

private abbrev source : TypeSignature.WithUniverses.{1, 0, 0} where
  types := Ty SortName
  effects := Unit
  prim := { Instr := Bool }

private abbrev target : TypeSignature.WithUniverses.{1, 0, 0} where
  types := Ty SortName
  effects := Bool
  prim := { Instr := Opcode }

private abbrev rename : source ⟶ target where
  signatureMap :=
    { instr := fun b => if b then Opcode.pong else Opcode.ping
      ty := Ty.map (fun a => ⟨!a.down⟩)
      eff := fun _ => true
      source := fun _ => rfl
      target := fun _ => rfl
      effect := fun _ => rfl }
  products := ⟨rfl, fun _ _ => rfl⟩
  sums := ⟨rfl, fun _ _ => rfl⟩

private instance : rename.signatureMap.PreservesProducts := rename.products
private instance : rename.signatureMap.PreservesSums := rename.sums

private inductive Event : Type → Type
  | call (op : Opcode) : Event Nat

private def model : Model (κ := SortName) Event Opcode where
  instructions :=
    { denote := fun op _ => vis (.call op) (fun _ => pure PUnit.unit)
      denotePure := fun _ h => Bool.noConfusion h
      denote_pure := fun _ h => Bool.noConfusion h }
  raw := fun op _ => vis (.call op) (fun _ => pure .unit)
  compatible := by
    dsimp only
    intro op input
    simp only [vis_bind]
    congr 1
    funext reply
    change (pure .unit : Tree Event (Value Runtime)) =
      ((pure PUnit.unit : Tree Event PUnit.{2}) >>= fun _ => pure .unit)
    rw [pure_bind]

private noncomputable abbrev weakJ := typeJ (m := ModelTree Event)

private noncomputable abbrev institution : Inst.{2, 1, 1, 0, 2} := rankedInstitution.{1, 0, 0} weakJ

private noncomputable def targetModel : (institution.I.obj target).Mod :=
  ShrinkHoms.toShrinkHoms (Discrete.mk (rankedModel model))

-- The room model is an actual event interpreter and the categorical map
-- changes atomic sorts, effects, and instruction syntax.
example (e : RankedEquation source.prim) :
    (institution.I.obj target).Sat targetModel (mapRanked rename.signatureMap e) ↔
      (institution.I.obj source).Sat ((institution.I.map rename).mod.obj targetModel) e :=
  (institution.I.map rename).sat targetModel e

private abbrev captured : BoundCtx (Ty SortName) 1 := .snoc .nil (.base ⟨false⟩)
private abbrev exits : List (Ty SortName) := [.unit, .unit]

private def table (i : Nat) (hi : LambdaSSA.At exits i .unit) :
    Table source.prim.Instr captured exits 0 where
  types _ := .unit
  block _ := .jump ⟨.unit, .unit⟩ (.exit hi)

private def entry (i : Nat) (hi : LambdaSSA.At exits i .unit) :
    RankedEntry source.prim.Instr captured exits :=
  ⟨0, table i hi, rfl, 0, ⟨.op true .unit, .op .unit⟩⟩

private def sentence : RankedEquation source.prim :=
  ⟨⟨1, captured, exits⟩, entry 0 rfl, entry 1 rfl⟩

example : (mapRanked rename.signatureMap sentence).1.bound.get ⟨0, Nat.zero_lt_succ 0⟩ =
    .base ⟨true⟩ := rfl
example : (mapRanked rename.signatureMap sentence).2.1.entry.1 = .op Opcode.pong .unit := rfl

example : (institution.I.obj target).Sat targetModel ((institution.I.map rename).sen sentence) ↔
    (institution.I.obj source).Sat ((institution.I.map rename).mod.obj targetModel) sentence :=
  (institution.I.map rename).sat targetModel sentence

private noncomputable abbrev finiteInstitution : Inst.{2, 1, 1, 0, 2} :=
  finiteExitInstitution.{1, 0, 0} weakJ

private noncomputable abbrev lowering : institution.I ⟶ finiteInstitution.I :=
  rankedFiniteExitNatural.{1, 0, 0} weakJ

-- The square compares whole corridors, including the model reduct.
example : institution.I.map rename ≫ lowering.app target =
    lowering.app source ≫ finiteInstitution.I.map rename :=
  lowering.naturality rename

-- The concrete visible model tests satisfaction of the mapped finite-exit
-- lowering against the original ranked sentence in the model reduct.
example : (finiteInstitution.I.obj target).Sat targetModel
      (mapFiniteExit rename.signatureMap (rankedFiniteExit sentence)) ↔
    (institution.I.obj source).Sat ((institution.I.map rename).mod.obj targetModel) sentence := by
  rw [← rankedFiniteExit_map]
  exact ((lowering.app target).sat targetModel (mapRanked rename.signatureMap sentence)).trans
    ((institution.I.map rename).sat targetModel sentence)

private def nativeEntry (i : Nat) (hi : LambdaSSA.At exits i .unit) :
    FiniteExit source.prim.Instr exits captured :=
  .br hi ⟨.op true .unit, .op .unit⟩

private def nativeSentence : FiniteExitEquation source.prim :=
  ⟨⟨1, captured, exits⟩, nativeEntry 0 rfl, nativeEntry 1 rfl⟩

example : ¬ FiniteExitRenderable nativeSentence := by
  rintro ⟨⟨p, hp⟩, _⟩
  cases hp

-- The visibly effectful branch at the second of two equal-typed positions
-- preserves its native arrow through the genuine weak-tree signature change.
example :
    denoteRanked weakJ (rankedModel model)
        ((readbackFiniteExitEntry (nativeEntry 1 rfl)).mapSignature rename.signatureMap) =
      CoherentRegionModel.denoteFiniteExit (P := target.prim) weakJ (rankedModel model) ((nativeEntry 1 rfl).mapSignature rename.signatureMap) :=
  (denote_readbackFiniteExitEntry_map rename.signatureMap (rankedModel model) _).trans
    (denote_readbackFiniteExitEntry (P := target.prim) (rankedModel model) _)

example :
    (institution.I.obj target).Sat targetModel (mapRanked rename.signatureMap (readbackFiniteExit nativeSentence)) ↔
      (finiteInstitution.I.obj target).Sat targetModel (mapFiniteExit rename.signatureMap nativeSentence) :=
  (sat_readbackFiniteExit_map rename.signatureMap targetModel nativeSentence).trans
    ((finiteExitRankedCorridor weakJ target.prim).sat targetModel (mapFiniteExit rename.signatureMap nativeSentence))

private noncomputable abbrev rankedClasses : Inst.{2, 1, 1, 0, 2} :=
  rankedSemanticInstitution.{1, 0, 0} weakJ

private noncomputable abbrev finiteExitClasses : Inst.{2, 1, 1, 0, 2} :=
  finiteExitSemanticInstitution.{1, 0, 0} weakJ

private noncomputable abbrev classIso : rankedClasses.I ≅ finiteExitClasses.I :=
  rankedFiniteExitSemanticNaturalIso.{1, 0, 0} weakJ

private noncomputable def rankedClass : (rankedClasses.I.obj source).Sen :=
  Quotient.mk (semSetoid (rankedRoom weakJ source.prim)) sentence

private noncomputable def nativeClass : (finiteExitClasses.I.obj source).Sen :=
  Quotient.mk (semSetoid (finiteExitRoom weakJ source.prim)) nativeSentence

example : ((classIso.inv.app source).sen ((classIso.hom.app source).sen rankedClass)) = rankedClass :=
  congrArg (fun c => c.sen rankedClass) ((classIso.app source).hom_inv_id)

-- A direct branch equation outside the exact image returns to its original class.
example : ((classIso.hom.app source).sen ((classIso.inv.app source).sen nativeClass)) = nativeClass :=
  congrArg (fun c => c.sen nativeClass) ((classIso.app source).inv_hom_id)

-- Readback commutes with the nonidentity signature map on the native branch class.
example : (classIso.inv.app target).sen ((finiteExitClasses.I.map rename).sen nativeClass) =
    (rankedClasses.I.map rename).sen ((classIso.inv.app source).sen nativeClass) :=
  congrArg (fun c => c.sen nativeClass) (classIso.inv.naturality rename)

-- Both quotient corridors keep the existing models. Satisfaction of the
-- mapped readback uses the actual event interpreter and its signature reduct.
example : (rankedClasses.I.obj target).Sat targetModel
      ((classIso.inv.app target).sen ((finiteExitClasses.I.map rename).sen nativeClass)) ↔
    (finiteExitRoom weakJ source.prim).Sat ((finiteExitClasses.I.map rename).mod.obj targetModel) nativeSentence :=
  ((classIso.inv.app target).sat targetModel ((finiteExitClasses.I.map rename).sen nativeClass)).trans
    ((finiteExitClasses.I.map rename).sat targetModel nativeClass)

end Silmaril.Isotope.Institution.Acyclic.Captured.WeakTreeRegression
