module

public import CompilesToExamples.CompactLayoutScalar.Fixture
public import Silmaril.Cerberus.Ail.Quote.Defs
public import Silmaril.Cerberus.Core.Quote.Defs
import Lean
import Std.Data.HashMap.Lemmas
meta import CompilesToExamples.CompactLayoutScalar.Fixture

@[expose] public section
namespace CompilesToExamples.CompactLayoutScalar

open Silmaril.Cerberus Silmaril.Compiler.C.Compact
open Silmaril.Project.CompilesTo Silmaril.Project.Shapes.C

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

attribute [local cbv_eval] Silmaril.Cerberus.Elaboration.Expressions.expression.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Elaboration.Functions.voidType.eq_def
attribute [local cbv_eval] List.mergeSort_pair List.mergeSort_nil List.mergeSort_singleton
attribute [local cbv_eval] Std.HashMap.isEmpty_emptyWithCapacity

private theorem fixtureTagIsOrdinary : "slab".startsWith "__cfront_vector" = false := by
  rw [String.startsWith_string_eq_false_iff]
  decide

private theorem decimalDigits (n : Nat) :
    Nat.toDigits 10 n = if n < 10 then [n.digitChar]
      else Nat.toDigits 10 (n / 10) ++ [(n % 10).digitChar] :=
  Nat.toDigits_eq_ite (by decide)

private theorem digitZero : Nat.digitChar 0 = '0' := Nat.digitChar_eq_zero.mpr rfl
private theorem digitOne : Nat.digitChar 1 = '1' := Nat.digitChar_eq_one.mpr rfl

attribute [local cbv_eval] fixtureTagIsOrdinary digitZero digitOne
attribute [local cbv_eval] decimalDigits Nat.repr_eq_ofList_toDigits Nat.toString_eq_ofList_toDigits

def ail : Ail.TypedProgram := ail_program% (include_str "../../compact-layout-scalar/field-cast.ail.sexp")
def doc : Codec.Document := core_document% (include_str "../../compact-layout-scalar/field-cast.core.sexp")

def inputs : ElaborationInputs :=
  { target := Silmaril.Compiler.Native.TargetCoherence.linuxLP64
    types := ⟨Map.ofList []⟩
    runtime := { stdlib := doc.bindings.stdlib, impl := doc.bindings.impl, aliases := [] }
    freshness := ⟨⟨[]⟩, 100, 100000⟩ }

theorem elaborates : inputs.run ail = .ok doc.bindings := by
  cbv

theorem projectsReadCast :
    (project ail).map (fun fixture =>
      (fixture.view.field, fixture.view.member, fixture.continuation)) =
    .ok (.value, ⟨.sint, 4⟩, code) := by
  cbv

theorem sourceLocations :
    (project ail).map (fun fixture => (fixture.member.origin, fixture.innerCast, fixture.outerCast)) =
      .ok (.region "" 8 30 "" 8 38, .region "" 8 15 "" 8 38, .region "" 8 10 "" 8 38) := by
  cbv

theorem result37 :
    (LayoutScalar.run (view 1 7) .int code (entry 1 7 37)).map Prod.fst = .ok ⟨.int, 37⟩ :=
  congrArg (·.map Prod.fst) (compactResult 1 7 (n := 37) (by decide))

theorem resultNegOne :
    (LayoutScalar.run (view 1 7) .int code (entry 1 7 (-1))).map Prod.fst = .ok ⟨.int, 255⟩ :=
  congrArg (·.map Prod.fst) (compactResult 1 7 (n := -1) (by decide))

theorem result300 :
    (LayoutScalar.run (view 1 7) .int code (entry 1 7 300)).map Prod.fst = .ok ⟨.int, 44⟩ :=
  congrArg (·.map Prod.fst) (compactResult 1 7 (n := 300) (by decide))

run_elab do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``LayoutScalar.signedIntRange, ``LayoutScalar.memberEntry, ``LayoutScalar.read_agrees, ``LayoutScalar.resume_agrees,
      ``LayoutScalar.run_agrees, ``LayoutScalar.run_readonly, ``admits, ``innerDefined, ``outerDefined, ``modelAgrees,
      ``elaborates, ``projectsReadCast, ``sourceLocations, ``result37, ``resultNegOne, ``result300] do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom in {decl}: {ax}"
    Lean.logInfo m!"{decl}: {axioms.toList}"

end CompilesToExamples.CompactLayoutScalar
