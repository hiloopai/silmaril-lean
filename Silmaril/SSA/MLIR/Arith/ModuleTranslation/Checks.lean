module

import Mathlib.Data.Fin.VecNotation
import Silmaril.Semantics.ModuleTranslation.CrossVocabulary.Thms
import Silmaril.SSA.MLIR.Arith.Thms

namespace Silmaril.MLIR.Arith.ModuleTranslationChecks

open Silmaril.Semantics
open Silmaril.Semantics.ModuleTranslation
open Silmaril.Semantics.ModuleTranslation.CrossVocabulary
open Silmaril.Isotope.LambdaSSA

private abbrev src : Syntax where
  Ty := Width
  Decl := ⟨fun _ => Nat⟩
  Body := ⟨fun p => match p.outputs with
    | [w] => Block p.inputs w
    | _ => Empty⟩

private abbrev dst : Syntax where
  Ty := Ty Width
  Decl := ⟨fun _ => Nat⟩
  Body := ⟨fun p => { r : Region Prim // Region.HasType p.inputs r p.outputs }⟩

private def sortMap : src.Ty → dst.Ty := Ty.base
private abbrev profileMap := Profile.map sortMap

/-- Total on the single-result arithmetic dialect, including blocks with isolated regions. -/
private def compileBody : ∀ p, src.Body p → dst.Body (profileMap p)
  | ⟨_, []⟩, impossible => impossible.elim
  | ⟨_, [_]⟩, block => ⟨block.toLambdaSSA, block.toLambdaSSA_hasType⟩
  | ⟨_, _ :: _ :: _⟩, impossible => impossible.elim

private def compilerGraph : Arrow src dst := Arrow.graph sortMap (fun _ bits => bits) compileBody

/-- Ports keep the layout width. Related bodies can be any pair at mapped profiles
with a well-typed target. The computable compiler selects a particular such body. -/
private def syntaxRelation : Arrow src dst := { compilerGraph with bodies := ⊤ }

theorem compiler_graph_le : compilerGraph ≤ syntaxRelation :=
  ⟨le_rfl, le_rfl, compilerGraph.bodies.property⟩

private def compileDecl (d : Sigma src.Decl.body) : Sigma dst.Decl.body :=
  ⟨profileMap d.1, d.2⟩

private def compileBag {shape : BagShape} (source : Bag shape src) : Bag shape dst where
  types := sortMap ∘ source.types
  state := sortMap ∘ source.state
  imports := compileDecl ∘ source.imports
  exports := compileDecl ∘ source.exports
  definitions i :=
    let ⟨p, abi, body⟩ := source.definitions i
    ⟨profileMap p, abi, compileBody p body⟩

theorem compile_bag_graph {shape : BagShape} :
    (compileBag (shape := shape)).graph ≤ Bag.rel compilerGraph := by
  rintro ⟨source, target⟩ rfl
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

private def i8 : Width := ⟨8, by decide⟩
private def i16 : Width := ⟨16, by decide⟩

private abbrev incId : FunctionBag.FunctionId := ⟨0, 0⟩
private abbrev squareId : FunctionBag.FunctionId := ⟨1, 0⟩

private abbrev cut : FunctionBag.Shape Width Unit where
  members := [incId, squareId]
  wires := []
  imports := []
  exports := [⟨⟨"inc8.entry", incId, none⟩, "inc8", i8, []⟩,
              ⟨⟨"square16.entry", squareId, none⟩, "square16", i16, []⟩]
  effects := []

theorem cut_valid : cut.Valid := by decide

private def symbol (id : FunctionBag.FunctionId) : String :=
  if id = incId then "inc8" else "square16"

private abbrev shape : BagShape := BagShape.ofFunctionBag cut symbol ["byte", "halfword"] []

private def inc8 : Block [i8] i8 :=
  .letOp (.constant 1) (.letOp (.binary .addi (.there .here) .here) (.yield .here))

private def square16 : Block [i16] i16 :=
  .letRegion .here (.letOp (.binary .muli .here .here) (.yield .here)) (.yield .here)

private def sourceBag : FunctionBag.Bag cut (Σ p, src.Decl p × src.Body p) Empty where
  body id := if id.val = incId then ⟨⟨[i8], [i8]⟩, 8, inc8⟩ else
    ⟨⟨[i16], [i16]⟩, 16, square16⟩
  residual := []

private def portDecl (w : Width) : Sigma src.Decl.body := ⟨⟨[w], [w]⟩, w.val⟩

private def source : Bag shape src :=
  Bag.ofFunctionBag sourceBag ![i8, i16] Fin.elim0
    (fun port => portDecl port.abi) (fun port => portDecl port.abi)

private def target : Bag shape dst := compileBag source

theorem compiled_both_bodies : (source, target) ∈ Bag.rel syntaxRelation :=
  Bag.rel_mono compiler_graph_le (compile_bag_graph rfl)

example : (target.definitions ⟨0, by decide⟩).2.2.val =
    .br 0 (.let₁ (.op (.constant i8 1) .unit)
      (.let₁ (.op (.binary .addi i8) (.pair (.var 1) (.var 0))) (.var 0))) := rfl

example : (target.definitions ⟨1, by decide⟩).2.2.val =
    .br 0 (.let₁ (.let₁ (.var 0) (.let₁ (.op (.binary .muli i16) (.pair (.var 0) (.var 0)))
      (.var 0))) (.var 0)) := rfl

private def wrongABI : Bag shape dst := { target with
  exports := ![⟨profileMap ⟨[i8], [i8]⟩, 16⟩, target.exports ⟨1, by decide⟩] }

theorem rejects_port_abi_mismatch : (source, wrongABI) ∉ Bag.rel syntaxRelation := by
  intro h
  let first : Fin shape.exports.length := ⟨0, by decide⟩
  have declared := h.2.2.2.1 first
  change compileDecl (source.exports first) = wrongABI.exports first at declared
  exact (by decide : (8 : Nat) ≠ 16) (congrArg Sigma.snd declared)

section IncompatibleMiddle

private abbrev bits : Syntax := ⟨Bool, ⟨fun _ => Unit⟩, ⟨fun _ => Unit⟩⟩

private def bitProfile (value : Bool) : Profile Bool := ⟨[], [value]⟩

private def selectBit (value : Bool) :
    Fiber (Profile.rel (⊤ : SetRel bits.Ty bits.Ty)) bits.Body bits.Body :=
  Fiber.weaken
    (show (Profile.map (fun _ : Bool => value)).graph ≤ Profile.rel (⊤ : SetRel Bool Bool) by
      rw [← Profile.rel_graph]
      exact Profile.rel_mono le_top)
    (Fiber.graph (Profile.map (fun _ => value)) (fun _ x => x))

private def separate : Arrow bits bits := ⟨⊤, selectBit false, selectBit true⟩
private def anyBit : Arrow bits bits := ⟨⊤, ⊤, ⊤⟩

private def bitRow : Σ p, bits.Decl p × bits.Body p := ⟨bitProfile false, (), ()⟩

/-- The declaration takes the false middle type and the body takes the true one. Both
composites exist independently, but there is no common middle definition. -/
theorem rejects_incompatible_middle :
    (bitRow, bitRow) ∈ (separate.compose anyBit).definition ∧
      (bitRow, bitRow) ∉ separate.definition.comp anyBit.definition := by
  constructor
  · exact ⟨⟨⟨bitProfile false, ()⟩, rfl, ⟨.nil, .cons trivial .nil⟩⟩,
           ⟨⟨bitProfile true, ()⟩, rfl, ⟨.nil, .cons trivial .nil⟩⟩⟩
  · rintro ⟨mid, ⟨hd, hb⟩, _⟩
    have decl : bitProfile false = mid.1 := congrArg Sigma.fst hd
    have body : bitProfile true = mid.1 := congrArg Sigma.fst hb
    have impossible : [false] = [true] := congrArg Profile.outputs (decl.trans body.symm)
    cases impossible

end IncompatibleMiddle

end Silmaril.MLIR.Arith.ModuleTranslationChecks
