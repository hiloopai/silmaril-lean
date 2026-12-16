module

public import Silmaril.Formats.Sqlite.ABI.Reflection.Fields.Defs

/-! # Reflection of the stock SQLite records and versioned unions -/

@[expose] public section
namespace Silmaril.SqliteABI.Reflection

def arms (xs : List (String × Atom)) : Members :=
  ⟨xs.length, fun i => (xs.get i).1, fun i => .atom (xs.get i).2⟩

instance (u : InternalUnion) : Reflected u :=
  ⟨.union, u.cName, arms u.fields, fun _ => rfl⟩

instance (u : InternalUnion) : Reflected (Member.embedded u) :=
  ⟨.union, u.cName, arms u.fields, fun _ => rfl⟩

/-- Scalar members and embedded unions use their own canonical object types. -/
def Field.ofMember : Member → Field
  | .atom a => .atom a
  | .embedded u => .of u (by intro f; cases u <;> rfl)
  | .array k n => .of (Member.array k n) (fun _ => rfl)
  | .flex a => .of (Member.flex a) (fun _ => rfl)

theorem Field.ofMember_tree (m : Member) (f : Atom → Layout) :
    (Field.ofMember m).tree f = m.tree f := by cases m <;> rfl

def members {n : Nat} (get : Fin n → String × Member) : Members :=
  ⟨n, fun i => (get i).1, fun i => Field.ofMember (get i).2⟩

theorem members_tree {n : Nat} (get : Fin n → String × Member) (k : CLayout.Kind)
    (label : String) (f : Atom → Layout) :
    namedRecord label k get (fun m => m.tree f) = (members get).tree k label f := by
  unfold namedRecord Members.tree Members.child members
  simp only [Field.ofMember_tree]

instance (r : Aggregate) : Reflected r :=
  ⟨r.kind, r.cName, members r.member, members_tree _ _ _⟩

instance (s : PublicStruct) : Reflected s :=
  ⟨.struct, s.cName, members s.fields.get, members_tree _ _ _⟩

instance (s : InternalStruct) : Reflected s :=
  ⟨.struct, s.cName, members s.fields.get, members_tree _ _ _⟩

instance (t : MethodTable) : Reflected t :=
  ⟨t.aggregate.kind, t.aggregate.cName, members t.aggregate.member, members_tree _ _ _⟩

/-- Replace the by-value union itself, preserving all other instruction members. -/
def instructionField (p4 : Field) : Member → Field
  | .embedded .p4 => p4
  | m => Field.ofMember m

def instructionMembers (p4 : Field) : Members :=
  let fs := InternalStruct.vdbeOp.fields
  ⟨fs.length, fun i => (fs.get i).1, fun i => instructionField p4 (fs.get i).2⟩

theorem instructionField_tree (p4 : Field) (m : Member) (f : Atom → Layout) :
    (instructionField p4 m).tree f =
      (match m with | .embedded .p4 => p4.tree f | other => other.tree f) := by
  unfold instructionField
  split <;> simp [Field.ofMember_tree, *]

theorem instructionMembers_tree (p4 : Field) (f : Atom → Layout) :
    instructionTree f (p4.tree f) =
      (instructionMembers p4).tree .struct InternalStruct.vdbeOp.cName f := by
  unfold instructionTree namedRecord Members.tree Members.child instructionMembers
  simp only [instructionField_tree]
  rfl

abbrev p4V35103 : Reflected V35103.Variant.p4 :=
  ⟨.union, InternalUnion.p4.cName, arms V35103.p4Fields, fun _ => rfl⟩

abbrev p4V35300 : Reflected V35300.Variant.p4 :=
  ⟨.union, InternalUnion.p4.cName, arms V35300.p4Fields, fun _ => rfl⟩

instance : (v : V35103.Variant) → Reflected v
  | .p4 => p4V35103
  | .vdbeOp =>
    letI := p4V35103
    let p4 := Field.of V35103.Variant.p4 (fun _ => rfl)
    ⟨.struct, InternalStruct.vdbeOp.cName, instructionMembers p4, instructionMembers_tree p4⟩

instance : (v : V35300.Variant) → Reflected v
  | .p4 => p4V35300
  | .backup => ⟨.struct, InternalStruct.backup.cName, members V35300.backupFields.get, members_tree _ _ _⟩
  | .vdbeOp =>
    letI := p4V35300
    let p4 := Field.of V35300.Variant.p4 (fun _ => rfl)
    ⟨.struct, InternalStruct.vdbeOp.cName, instructionMembers p4, instructionMembers_tree p4⟩

instance (s : PublicStruct) : CReflect.StructLike (Object (Aggregate.header s)) :=
  ⟨(membersOf (Aggregate.header s)).slots⟩
instance (s : InternalStruct) : CReflect.StructLike (Object (Aggregate.internal s)) :=
  ⟨(membersOf (Aggregate.internal s)).slots⟩
instance (t : MethodTable) : CReflect.StructLike (Object t) := ⟨(membersOf t).slots⟩

instance (s : PublicStruct) : CReflect.StructLike (Stable.Struct s) := ⟨(membersOf s).slots⟩
instance (s : InternalStruct) : CReflect.StructLike (V35401.Struct s) := ⟨(membersOf s).slots⟩
instance : CReflect.StructLike V35300.Backup := ⟨(membersOf V35300.Variant.backup).slots⟩
instance : CReflect.StructLike V35300.VdbeOp := ⟨(membersOf V35300.Variant.vdbeOp).slots⟩
instance : CReflect.StructLike V35103.VdbeOp := ⟨(membersOf V35103.Variant.vdbeOp).slots⟩

end Silmaril.SqliteABI.Reflection
