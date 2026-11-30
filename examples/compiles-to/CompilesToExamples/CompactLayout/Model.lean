module

public import Silmaril.Compiler.C.Compact.Layout.Thms
public import Silmaril.Compiler.C.Compact.Layout.Codec
meta import Silmaril.Compiler.C.Compact.Layout.Codec

@[expose] public section
namespace CompilesToExamples.CompactLayout

open Silmaril.Compiler.C Silmaril.Compiler.C.Compact.Layout

def arrayEntry : State :=
  { objects := fun id => match id with
      | 10 => some (.array .sint [some 11, some (-7), none])
      | 11 => some (.array .sint [some 19, some 23, some 29])
      | 12 => some (.array .sint [])
      | _ => none }

def start : ArrayPtr := ⟨10, .sint, 0⟩
def arrayRead : Expr := .read start 1
def arrayPast : Expr := .offset start 3
def slabSize : Expr := .sizeof .padded
def slabOffset : Expr := .offsetof .padded .value

theorem arrayExamples :
    evalValue arrayRead arrayEntry = .ok (.signed .sint (-7)) ∧
    evalValue arrayPast arrayEntry = .ok (.pointer ⟨10, .sint, 12⟩) ∧
    evalValue (.read start 3) arrayEntry = .error .outOfBounds ∧
    evalValue (.read ⟨10, .sint, 12⟩ (-3)) arrayEntry = .ok (.signed .sint 11) ∧
    evalValue (.read ⟨11, .sint, 0⟩ 1) arrayEntry = .ok (.signed .sint 23) := by
  repeat' apply And.intro <;> cbv

theorem arrayRejections :
    evalValue (.read start 2) arrayEntry = .error .uninitialized ∧
    evalValue (.offset start 4) arrayEntry = .error .outOfBounds ∧
    evalValue (.offset start (-1)) arrayEntry = .error .outOfBounds ∧
    evalValue (.offset ⟨10, .sint, 16⟩ (-1)) arrayEntry = .error .outOfBounds ∧
    evalValue (.offset start (2^61)) arrayEntry = .error .displacementOverflow ∧
    evalValue (.offset start (2^63)) arrayEntry = .error .displacementOverflow ∧
    load arrayEntry ⟨10, .sint, 1⟩ = .error .unaligned ∧
    load arrayEntry ⟨10, .schar, 0⟩ = .error .typeMismatch ∧
    load arrayEntry ⟨12, .sint, 0⟩ = .error .invalidExtent ∧
    load arrayEntry ⟨13, .sint, 0⟩ = .error .missingObject := by
  repeat' apply And.intro <;> cbv

def fieldRef : StructRef := ⟨0, 5, .pair⟩

def fieldEntry : State :=
  { objects := fun id =>
      if id = fieldRef.object then
        some (.struct fieldRef.tag fieldRef.shape (fun field => if field = .value then some 37 else none))
      else none }

theorem memberRejections :
    readMember fieldEntry { fieldRef with tag := 6 } .value = .error .identityMismatch ∧
    readMember fieldEntry { fieldRef with shape := .padded } .value = .error .typeMismatch ∧
    readMember fieldEntry fieldRef .prefix = .error .uninitialized ∧
    readMember fieldEntry fieldRef .tail = .error .missingMember ∧
    evalValue (.offsetof .pair .tail) fieldEntry = .error .missingMember ∧
    readSigned .schar (some 128) = .error .signedRange := by
  repeat' apply And.intro <;> cbv

def view : Projection := ⟨fieldRef, .value, ⟨.sint, 4⟩⟩
def projectedEntry : FieldState := ⟨some 37, fun _ => none⟩
def localDecl : Decl := ⟨0, .sint⟩

theorem relatedEntry : view.StateRel fieldEntry projectedEntry :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem readThenReturn :
    (((view.readBody localDecl (.branch (.local 0) (.ret (.local 0)) .skip)).run semantics
      fieldEntry).map Prod.fst) = .ok (.returned (.signed .sint 37)) := by
  cbv

theorem projectedContinuation :
    Flow.ResultRel view.StateRel Eq (Flow.Control.Rel Eq)
      ((view.readBody localDecl (.branch (.local 0) (.ret (.local 0)) .skip)).run semantics fieldEntry)
      ((FieldExpr.readBody localDecl (.branch (.local 0) (.ret (.local 0)) .skip)).run
        view.semantics projectedEntry) :=
  read_continuation view localDecl (.branch (.local 0) (.ret (.local 0)) .skip) relatedEntry

#guard [arrayRead, arrayPast, slabSize, slabOffset, .local 3, .member fieldRef .value,
    .offset ⟨0, .schar, 1⟩ (-1)].all fun expr =>
  decide (Expr.decode expr.encode = .ok expr)
#guard ["(compact-c-layout-v2 (sizeof padded))", "(compact-c-layout-lp64-v1 (sizeof union))",
    "(compact-c-layout-lp64-v1 (member 0 0 padded bitfield))",
    "(compact-c-layout-lp64-v1 (read -1 0 sint 0))",
    "(compact-c-layout-lp64-v1 (read 1 0 uint 0))",
    "(compact-c-layout-lp64-v1 (pointer-cast 0))",
    "(compact-c-layout-lp64-v1 (sizeof pair) (sizeof padded))",
    "(compact-c-layout-lp64-v1 (sizeof pair)) trailing"].all fun text =>
  !(Expr.decode text).isOk

end CompilesToExamples.CompactLayout
