module

public import Silmaril.Compiler.C.Compact.Layout.Defs
public import Silmaril.Compiler.C.Flow.Thms
import Silmaril.Proofs.Compiler.C.CompactLayout

public section
namespace Silmaril.Compiler.C.Compact.Layout

open Silmaril.Cerberus

theorem sizeAlign (shape : Slab) (tag : Sym) :
    (Mem.Concrete.typeLayout 64 (shape.tags tag) (.mk [] (.struct tag))).map
      (fun layout => (layout.size, layout.align)) =
    .ok ((shape.size : Int), (shape.align : Int)) :=
  Proofs.Compiler.C.CompactLayout.sizeAlign shape tag

theorem memberOffsets (shape : Slab) (tag : Sym) :
    Mem.Concrete.memberOffsets 64 (shape.tags tag) tag =
      .ok (shape.fields.filterMap fun field =>
        (shape.member field).map fun member =>
          (⟨.unknown, field.name⟩, member.ty.ctype, (member.offset : Int))) :=
  Proofs.Compiler.C.CompactLayout.memberOffsets shape tag

theorem signedLayout (ty : SignedType) (tags : Mem.Concrete.Tags) :
    (Mem.Concrete.typeLayout 64 tags ty.ctype).map (fun layout => (layout.size, layout.align)) =
      .ok ((ty.width : Int), (ty.width : Int)) :=
  Proofs.Compiler.C.CompactLayout.signedLayout ty tags

theorem ptrdiffBounds :
    Mem.Concrete.integerBounds .ptrdiff =
      some (-((maxDisplacement : Int) + 1), (maxDisplacement : Int)) :=
  Proofs.Compiler.C.CompactLayout.ptrdiffBounds

theorem memberBounds {shape : Slab} {field : Field} {member : Member}
    (found : shape.member field = some member) :
    member.offset % member.ty.width = 0 ∧
    member.offset + member.ty.width ≤ shape.size ∧
    shape.size % shape.align = 0 :=
  Proofs.Compiler.C.CompactLayout.memberBounds found

theorem memberAddress {shape : Slab} {field : Field} {member : Member} {base : Nat}
    (found : shape.member field = some member) (baseAligned : base % shape.align = 0) :
    (base + member.offset) % member.ty.width = 0 ∧
      base + member.offset + member.ty.width ≤ base + shape.size :=
  Proofs.Compiler.C.CompactLayout.memberAddress found baseAligned

theorem locateMember_at {state : State} {ref : StructRef} {field : Field} {member : Member}
    {cells : Field → Option Int}
    (entry : state.objects ref.object = some (.struct ref.tag ref.shape cells))
    (found : ref.shape.member field = some member) :
    locateMember state ref field = .ok (⟨ref, field, member⟩, cells field) :=
  Proofs.Compiler.C.CompactLayout.locateMember_at entry found

theorem readMember_at {state : State} {ref : StructRef} {field : Field} {member : Member}
    {cells : Field → Option Int}
    (entry : state.objects ref.object = some (.struct ref.tag ref.shape cells))
    (found : ref.shape.member field = some member) :
    readMember state ref field = readSigned member.ty (cells field) :=
  Proofs.Compiler.C.CompactLayout.readMember_at entry found

theorem arrayCells_at {state : State} {ptr : ArrayPtr} {cells : List (Option Int)}
    (entry : state.objects ptr.object = some (.array ptr.elem cells))
    (extent : 0 < cells.length * ptr.elem.width ∧ cells.length * ptr.elem.width ≤ maxDisplacement)
    (bound : ptr.displacement ≤ cells.length * ptr.elem.width)
    (aligned : ptr.displacement % ptr.elem.width = 0) :
    arrayCells state ptr = .ok cells :=
  Proofs.Compiler.C.CompactLayout.arrayCells_at entry extent bound aligned

theorem offset_at {state : State} {ptr : ArrayPtr} {cells : List (Option Int)} {index : Int}
    (array : arrayCells state ptr = .ok cells)
    (representable : (fitsDisplacement index && fitsDisplacement (index * ptr.elem.width)) = true)
    (bound : 0 ≤ (ptr.displacement : Int) + index * ptr.elem.width ∧
      (ptr.displacement : Int) + index * ptr.elem.width ≤ (cells.length * ptr.elem.width : Nat)) :
    offset state ptr index =
      .ok { ptr with displacement := ((ptr.displacement : Int) + index * ptr.elem.width).toNat } :=
  Proofs.Compiler.C.CompactLayout.offset_at array representable bound

theorem offset_identity {state : State} {ptr next : ArrayPtr} {index : Int}
    (formed : offset state ptr index = .ok next) :
    next = { ptr with displacement := ((ptr.displacement : Int) + index * ptr.elem.width).toNat } :=
  Proofs.Compiler.C.CompactLayout.offset_identity formed

theorem offset_elements {state : State} {object i j : Nat} {elem : SignedType}
    {cells : List (Option Int)} {index : Int}
    (array : arrayCells state ⟨object, elem, i * elem.width⟩ = .ok cells)
    (representable : (fitsDisplacement index && fitsDisplacement (index * elem.width)) = true)
    (sum : (i : Int) + index = (j : Int)) (bound : j ≤ cells.length) :
    offset state ⟨object, elem, i * elem.width⟩ index = .ok ⟨object, elem, j * elem.width⟩ :=
  Proofs.Compiler.C.CompactLayout.offset_elements array representable sum bound

theorem load_at {state : State} {object index : Nat} {elem : SignedType}
    {cells : List (Option Int)} {observed : Option Int}
    (array : arrayCells state ⟨object, elem, index * elem.width⟩ = .ok cells)
    (cell : cells[index]? = some observed) :
    load state ⟨object, elem, index * elem.width⟩ = readSigned elem observed :=
  Proofs.Compiler.C.CompactLayout.load_at array cell

theorem onePast {state : State} {ptr : ArrayPtr} {cells : List (Option Int)} {index : Int}
    (array : arrayCells state ptr = .ok cells)
    (entry : state.objects ptr.object = some (.array ptr.elem cells))
    (extent : 0 < cells.length * ptr.elem.width ∧ cells.length * ptr.elem.width ≤ maxDisplacement)
    (representable : (fitsDisplacement index && fitsDisplacement (index * ptr.elem.width)) = true)
    (endOffset : (ptr.displacement : Int) + index * ptr.elem.width =
      (cells.length * ptr.elem.width : Nat)) :
    let past := { ptr with displacement := cells.length * ptr.elem.width }
    offset state ptr index = .ok past ∧ load state past = .error .outOfBounds :=
  Proofs.Compiler.C.CompactLayout.onePast array entry extent representable endOffset

theorem eval_readonly {expr : Expr} {state updated : State} {value : Value}
    (ran : semantics.eval expr state = .ok (value, updated)) : updated = state :=
  Proofs.Compiler.C.CompactLayout.eval_readonly ran

theorem projection_agrees (view : Projection) :
    Flow.Semantics.Agrees semantics view.semantics Eq view.ExprRel view.StateRel Eq Eq :=
  Proofs.Compiler.C.CompactLayout.projection_agrees view

theorem read_continuation (view : Projection) (decl : Decl) {rest : Flow.Stmt Decl Expr}
    {rest' : Flow.Stmt Decl FieldExpr} (code : Flow.Stmt.Rel Eq view.ExprRel rest rest') :
    Flow.Step.Agrees view.StateRel Eq (Flow.Control.Rel Eq)
      ((view.readBody decl rest).run semantics) ((FieldExpr.readBody decl rest').run view.semantics) :=
  Proofs.Compiler.C.CompactLayout.read_continuation view decl code

end Silmaril.Compiler.C.Compact.Layout
