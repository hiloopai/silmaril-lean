module

public import Silmaril.Compiler.C.Compact.Layout.Defs
public import Silmaril.Compiler.C.Flow.Thms

public section
namespace Silmaril.Proofs.Compiler.C.CompactLayout

open Silmaril.Compiler.C
open Silmaril.Compiler.C.Compact.Layout
open Silmaril.Cerberus

@[local simp] private theorem okBind {α β ε : Type} (a : α) (next : α → Except ε β) :
    (Except.ok a >>= next) = next a := rfl

@[local simp] private theorem errorBind {α β ε : Type} (error : ε) (next : α → Except ε β) :
    (Except.error error >>= next) = .error error := rfl

private theorem tagLookup (shape : Slab) (tag : Sym) :
    (shape.tags tag).lookup tag = some (.unknown, shape.tagDefinition) := by
  simp [Mem.Concrete.Tags.lookup, Slab.tags, Map.ofList]

private def layoutMembers (shape : Slab) : List (Identifier × Ctype × Int) :=
  shape.fields.filterMap fun field =>
    (shape.member field).map fun member =>
      (⟨.unknown, field.name⟩, member.ty.ctype, (member.offset : Int))

private theorem typeLayout (shape : Slab) (tag : Sym) :
    Mem.Concrete.typeLayout 64 (shape.tags tag) (.mk [] (.struct tag)) =
      .ok ⟨shape.size, shape.align, layoutMembers shape⟩ := by
  unfold Mem.Concrete.typeLayout
  simp only [tagLookup]
  cases shape <;> rfl

theorem sizeAlign (shape : Slab) (tag : Sym) :
    (Mem.Concrete.typeLayout 64 (shape.tags tag) (.mk [] (.struct tag))).map
      (fun layout => (layout.size, layout.align)) =
    .ok ((shape.size : Int), (shape.align : Int)) := by
  rw [typeLayout]
  rfl

theorem memberOffsets (shape : Slab) (tag : Sym) :
    Mem.Concrete.memberOffsets 64 (shape.tags tag) tag =
      .ok (shape.fields.filterMap fun field =>
        (shape.member field).map fun member =>
          (⟨.unknown, field.name⟩, member.ty.ctype, (member.offset : Int))) := by
  simp only [Mem.Concrete.memberOffsets, typeLayout, tagLookup]
  cases shape <;> rfl

theorem signedLayout (ty : SignedType) (tags : Mem.Concrete.Tags) :
    (Mem.Concrete.typeLayout 64 tags ty.ctype).map (fun layout => (layout.size, layout.align)) =
      .ok ((ty.width : Int), (ty.width : Int)) := by
  cases ty <;> rfl

theorem ptrdiffBounds :
    Mem.Concrete.integerBounds .ptrdiff =
      some (-((maxDisplacement : Int) + 1), (maxDisplacement : Int)) := rfl

theorem memberBounds {shape : Slab} {field : Field} {member : Member}
    (found : shape.member field = some member) :
    member.offset % member.ty.width = 0 ∧
    member.offset + member.ty.width ≤ shape.size ∧
    shape.size % shape.align = 0 := by
  cases shape <;> cases field <;> cases found <;> decide

theorem memberAddress {shape : Slab} {field : Field} {member : Member} {base : Nat}
    (found : shape.member field = some member) (baseAligned : base % shape.align = 0) :
    (base + member.offset) % member.ty.width = 0 ∧
      base + member.offset + member.ty.width ≤ base + shape.size := by
  refine ⟨?_, by rw [Nat.add_assoc]; exact Nat.add_le_add_left (memberBounds found).2.1 _⟩
  cases shape <;> cases field <;> cases found <;>
    simp_all [Slab.align, SignedType.width, Nat.mod_one]

theorem locateMember_at {state : State} {ref : StructRef} {field : Field} {member : Member}
    {cells : Field → Option Int}
    (entry : state.objects ref.object = some (.struct ref.tag ref.shape cells))
    (found : ref.shape.member field = some member) :
    locateMember state ref field = .ok (⟨ref, field, member⟩, cells field) := by
  simp [locateMember, entry, found]

theorem readMember_at {state : State} {ref : StructRef} {field : Field} {member : Member}
    {cells : Field → Option Int}
    (entry : state.objects ref.object = some (.struct ref.tag ref.shape cells))
    (found : ref.shape.member field = some member) :
    readMember state ref field = readSigned member.ty (cells field) := by
  simp [readMember, locateMember_at entry found]

theorem arrayCells_at {state : State} {ptr : ArrayPtr} {cells : List (Option Int)}
    (entry : state.objects ptr.object = some (.array ptr.elem cells))
    (extent : 0 < cells.length * ptr.elem.width ∧ cells.length * ptr.elem.width ≤ maxDisplacement)
    (bound : ptr.displacement ≤ cells.length * ptr.elem.width)
    (aligned : ptr.displacement % ptr.elem.width = 0) :
    arrayCells state ptr = .ok cells := by
  simp [arrayCells, entry, extent, bound, aligned]

theorem offset_at {state : State} {ptr : ArrayPtr} {cells : List (Option Int)} {index : Int}
    (array : arrayCells state ptr = .ok cells)
    (representable : (fitsDisplacement index && fitsDisplacement (index * ptr.elem.width)) = true)
    (bound : 0 ≤ (ptr.displacement : Int) + index * ptr.elem.width ∧
      (ptr.displacement : Int) + index * ptr.elem.width ≤ (cells.length * ptr.elem.width : Nat)) :
    offset state ptr index =
      .ok { ptr with displacement := ((ptr.displacement : Int) + index * ptr.elem.width).toNat } := by
  have upper : (ptr.displacement : Int) + index * ptr.elem.width ≤
      (cells.length : Int) * ptr.elem.width := by simpa using bound.2
  simp [offset, array, representable, bound.1, upper]

theorem offset_identity {state : State} {ptr next : ArrayPtr} {index : Int}
    (formed : offset state ptr index = .ok next) :
    next = { ptr with displacement := ((ptr.displacement : Int) + index * ptr.elem.width).toNat } := by
  cases h : arrayCells state ptr with
  | error err => simp [offset, h] at formed
  | ok cells =>
    simp only [offset, h, okBind] at formed
    split at formed
    · contradiction
    · split at formed
      · cases formed
        rfl
      · contradiction

theorem offset_elements {state : State} {object i j : Nat} {elem : SignedType}
    {cells : List (Option Int)} {index : Int}
    (array : arrayCells state ⟨object, elem, i * elem.width⟩ = .ok cells)
    (representable : (fitsDisplacement index && fitsDisplacement (index * elem.width)) = true)
    (sum : (i : Int) + index = (j : Int)) (bound : j ≤ cells.length) :
    offset state ⟨object, elem, i * elem.width⟩ index = .ok ⟨object, elem, j * elem.width⟩ := by
  have equation : (↑(i * elem.width) : Int) + index * elem.width = (↑(j * elem.width) : Int) := by
    simp only [Int.natCast_mul, ← Int.add_mul, sum]
  have within : (↑(j * elem.width) : Int) ≤ (cells.length * elem.width : Nat) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_right elem.width bound)
  have bounds : 0 ≤ (↑(i * elem.width) : Int) + index * elem.width ∧
      (↑(i * elem.width) : Int) + index * elem.width ≤ (cells.length * elem.width : Nat) := by
    rw [equation]
    exact ⟨Int.natCast_nonneg _, within⟩
  rw [offset_at array representable bounds, equation]
  rfl

theorem load_at {state : State} {object index : Nat} {elem : SignedType}
    {cells : List (Option Int)} {observed : Option Int}
    (array : arrayCells state ⟨object, elem, index * elem.width⟩ = .ok cells)
    (cell : cells[index]? = some observed) :
    load state ⟨object, elem, index * elem.width⟩ = readSigned elem observed := by
  have bound : index < cells.length := by
    by_contra! outside
    simp [List.getElem?_eq_none outside] at cell
  have width : 0 < elem.width := by cases elem <;> decide
  have within := Nat.mul_lt_mul_of_pos_right bound width
  have atIndex := Nat.mul_div_cancel index width
  simp [load, array, within, atIndex, cell]

theorem onePast {state : State} {ptr : ArrayPtr} {cells : List (Option Int)} {index : Int}
    (array : arrayCells state ptr = .ok cells)
    (entry : state.objects ptr.object = some (.array ptr.elem cells))
    (extent : 0 < cells.length * ptr.elem.width ∧ cells.length * ptr.elem.width ≤ maxDisplacement)
    (representable : (fitsDisplacement index && fitsDisplacement (index * ptr.elem.width)) = true)
    (endOffset : (ptr.displacement : Int) + index * ptr.elem.width =
      (cells.length * ptr.elem.width : Nat)) :
    let past := { ptr with displacement := cells.length * ptr.elem.width }
    offset state ptr index = .ok past ∧ load state past = .error .outOfBounds := by
  have aligned : (cells.length * ptr.elem.width) % ptr.elem.width = 0 := Nat.mul_mod_left _ _
  have formed := offset_at array representable
    (by rw [endOffset]; exact ⟨Int.natCast_nonneg _, Int.le_refl _⟩)
  simp only [endOffset, Int.toNat_natCast] at formed
  let past := { ptr with displacement := cells.length * ptr.elem.width }
  have atEnd : arrayCells state past = .ok cells :=
    arrayCells_at (ptr := past) entry extent (Nat.le_refl _) aligned
  exact ⟨formed, by simp [load, atEnd, past]⟩

theorem eval_readonly {expr : Expr} {state updated : State} {value : Value}
    (ran : semantics.eval expr state = .ok (value, updated)) : updated = state := by
  cases result : evalValue expr state <;> simp [semantics, result, Except.map] at ran
  exact ran.2.symm

theorem projection_agrees (view : Projection) :
    Flow.Semantics.Agrees semantics view.semantics Eq view.ExprRel view.StateRel Eq Eq := by
  constructor
  · intro lhs rhs expr src dst related
    have ⟨cells, entry, member, observed, slots⟩ := related
    have preserved : view.StateRel src dst := ⟨cells, entry, member, observed, slots⟩
    cases expr with
    | read =>
      simp only [semantics, Projection.semantics, evalValue, readMember_at entry member, observed]
      cases readSigned view.member.ty dst.observed <;>
        simp [Except.map, Flow.ResultRel, preserved]
    | «local» slot =>
      simp only [semantics, Projection.semantics, evalValue, slots]
      cases readSlot dst.slots slot <;> simp [Except.map, Flow.ResultRel, preserved]
  · intro decl decl' declEq value value' valueEq src dst related
    subst decl'
    subst value'
    obtain ⟨cells, entry, member, observed, slots⟩ := related
    simp only [semantics, Projection.semantics, slots]
    cases initSlot dst.slots decl value with
    | error stop => rfl
    | ok updated => exact ⟨rfl, cells, entry, member, observed, rfl⟩
  · intro value value' valueEq src dst related
    subst value'
    simp only [semantics, Projection.semantics]
    cases truthValue value with
    | error stop => rfl
    | ok result => exact ⟨rfl, related⟩

theorem read_continuation (view : Projection) (decl : Decl) {rest : Flow.Stmt Decl Expr}
    {rest' : Flow.Stmt Decl FieldExpr} (code : Flow.Stmt.Rel Eq view.ExprRel rest rest') :
    Flow.Step.Agrees view.StateRel Eq (Flow.Control.Rel Eq)
      ((view.readBody decl rest).run semantics) ((FieldExpr.readBody decl rest').run view.semantics) :=
  Flow.Body.run_agrees (.cons rfl .read .nil) code (projection_agrees view)

end Silmaril.Proofs.Compiler.C.CompactLayout
