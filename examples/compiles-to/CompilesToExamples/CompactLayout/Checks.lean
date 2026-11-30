module

public import CompilesToExamples.CompactLayout.Fixture
public import CompilesToExamples.CompactLayout.Model
public import Silmaril.Cerberus.Ail.Quote.Defs
public import Silmaril.Cerberus.Core.Quote.Defs
import Std.Data.HashMap.Lemmas
meta import CompilesToExamples.CompactLayout.Fixture
meta import CompilesToExamples.CompactLayout.Model

@[expose] public section
namespace CompilesToExamples.CompactLayout

open Silmaril.Cerberus Silmaril.Cerberus.Ail Silmaril.Compiler.C.Compact.Layout
open Silmaril.Project.CompilesTo Silmaril.Project.Shapes.C

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

attribute [local cbv_eval] Silmaril.Cerberus.Elaboration.Expressions.expression.eq_def
attribute [local cbv_eval] List.mergeSort_pair List.mergeSort_nil List.mergeSort_singleton
attribute [local cbv_eval] Std.HashMap.isEmpty_emptyWithCapacity

private theorem decimalDigits (n : Nat) :
    Nat.toDigits 10 n = if n < 10 then [n.digitChar]
      else Nat.toDigits 10 (n / 10) ++ [(n % 10).digitChar] :=
  Nat.toDigits_eq_ite (by decide)

private theorem fixtureTagIsOrdinary : "slab".startsWith "__cfront_vector" = false := by
  rw [String.startsWith_string_eq_false_iff]
  decide

private theorem digitZero : Nat.digitChar 0 = '0' := Nat.digitChar_eq_zero.mpr rfl
private theorem digitOne : Nat.digitChar 1 = '1' := Nat.digitChar_eq_one.mpr rfl
private theorem digitEight : Nat.digitChar 8 = '8' := Nat.digitChar_eq_eight.mpr rfl

attribute [local cbv_eval] digitZero digitOne digitEight

attribute [local cbv_eval] decimalDigits Nat.repr_eq_ofList_toDigits Nat.toString_eq_ofList_toDigits
attribute [local cbv_eval] Int.repr_eq_ite String.foldl_eq_foldl_toList fixtureTagIsOrdinary

def ail : TypedProgram := ail_program% (include_str "../../compact-layout/member.ail.sexp")
def doc : Codec.Document := core_document% (include_str "../../compact-layout/member.core.sexp")
def core : Codec.FileBindings := doc.bindings
def sizeofAil : TypedProgram := ail_program% (include_str "../../compact-layout/sizeof.ail.sexp")
def offsetofAil : TypedProgram := ail_program% (include_str "../../compact-layout/offsetof.ail.sexp")
def offsetAil : TypedProgram := ail_program% (include_str "../../compact-layout/offset.ail.sexp")

def memberText : String := include_str "../../compact-layout/member.sexp"
def originsText : String := include_str "../../compact-layout/member.origins.sexp"

def memberArtifact (program : TypedProgram) : Except String (String × String) := do
  let fixture ← projectMember program
  return (fixture.expr.encode, fixture.originText)

theorem memberProjection : memberArtifact ail = .ok (memberText, originsText) := by
  cbv

theorem elaboratesMember : ElabAil ail = .ok core := by
  cbv

theorem layoutQueries :
    queryResult sizeofAil = some 12 ∧ queryResult offsetofAil = some 4 ∧
    evalValue slabSize fieldEntry = .ok (.size 12) ∧
    evalValue slabOffset fieldEntry = .ok (.size 4) := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> cbv

def queryRefusal : Silmaril.Cerberus.Elaboration.State.Error :=
  .message ("unsupported: actual expression form is outside supported scalar/object operations, " ++
    "integer conditionals and normal fixed-integer direct calls")

theorem elabRefusals :
    ElabAil sizeofAil = .error queryRefusal ∧
    ElabAil offsetofAil = .error queryRefusal ∧
    ElabAil offsetAil = .error (.message "unsupported: arithmetic operands must have direct scalar arithmetic types") := by
  repeat' apply And.intro <;> cbv

def memberObservation (program : TypedProgram) (bindings : Codec.FileBindings) :
    Option (Bool × Except Stop Value × Option Int × Option Int) := do
  let fixture ← (projectMember program).toOption
  return (fixture.entriesRelated bindings, evalValue fixture.expr fixture.compact,
    fixture.c2Result program, (fixture.coreResult bindings).map Prod.fst)

theorem compactMember :
    ((projectMember ail).map fun fixture => evalValue fixture.expr fixture.compact) =
      .ok (.ok (.signed .sint 37)) := by
  cbv

-- Compiled check of the initialized entry relation and the three closed executions.
#guard decide (memberObservation ail core = some (true, .ok (.signed .sint 37), some 37, some 37))

def exactFrontend (source : String) (quoted : TypedProgram) (text : String) : Bool :=
  Probe.ailText quoted ++ "\n" == text &&
    match FrontendAil source with
    | .ok program => Probe.ailText program ++ "\n" == text
    | .error _ => false

#guard exactFrontend cText ail (include_str "../../compact-layout/member.ail.sexp")
#guard exactFrontend sizeofC sizeofAil (include_str "../../compact-layout/sizeof.ail.sexp")
#guard exactFrontend offsetofC offsetofAil (include_str "../../compact-layout/offsetof.ail.sexp")
#guard exactFrontend offsetC offsetAil (include_str "../../compact-layout/offset.ail.sexp")
#guard (Probe.document core) == (include_str "../../compact-layout/member.core.sexp")
#guard (projectMember ail).toOption.any fun fixture =>
  decide (Expr.decode memberText = .ok fixture.expr)
#guard slabSize.encode == (include_str "../../compact-layout/sizeof.sexp")
#guard slabOffset.encode == (include_str "../../compact-layout/offsetof.sexp")
#guard arrayRead.encode == (include_str "../../compact-layout/array-read.sexp")
#guard arrayPast.encode == (include_str "../../compact-layout/array-past.sexp")

#guard !(FrontendAil (cText.replace "int value;" "int value : 3;")).isOk
#guard match FrontendAil (cText.replace "struct slab" "union slab") with
  | .error _ => false
  | .ok program => !(projectMember program).isOk
#guard match FrontendAil (cText.replace "p->value" "((struct slab *)(void *)p)->value") with
  | .error _ => false
  | .ok program => !(projectMember program).isOk

end CompilesToExamples.CompactLayout
