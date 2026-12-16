module

public import Silmaril.Formats.Sqlite.ABI.Reflection.Defs
public import Silmaril.Formats.Sqlite.ABI.Reflection.Fields.Thms
public import Silmaril.Formats.Sqlite.ABI.Layout.Thms

/-! # Agreement of typed fields with the selected SQLite declaration -/

@[expose] public section
namespace Silmaril.SqliteABI.Reflection

variable {A ι : Type}

theorem aggregate_index (r : Aggregate) (name : String) :
    (membersOf r).index? name = r.index? name := rfl

theorem aggregate_placement (r : Aggregate) (p : Profile A ι) [ABI.Aligned p.abi ι] :
    (group r (ABI.field p)).placement = r.layout p := by
  rw [← r.placement_eq p]
  have h (i : Fin r.count) := congrArg LayoutTree.Tree.layout (Field.ofMember_tree (r.member i).2 (ABI.field p))
  exact congrArg (CLayout.aggregate r.kind false) (funext h)

theorem handle_target (h : Handle) :
    h.pointer.pointee? = some (.opaque h) := by cases h <;> decide +kernel

theorem Field.pointer?_ptr (s : String) :
    (Field.atom (.ptr s)).pointer? = some (inferInstance : PointerDecl (Object (Atom.ptr s))) :=
  rfl

theorem Field.pointer?_callback (sig : String) :
    (Field.atom (.callback sig)).pointer? =
      some (inferInstance : PointerDecl (Object (Atom.callback sig))) := rfl

theorem callback_target (sig : String) :
    PointerDecl.target? (Object (Atom.callback sig)) = some (FunctionType sig) := rfl

theorem unresolved_direct (s : String) :
    pointerInfo (Object (Atom.ptr s)) = .direct := rfl

/-- Every direct pointer is resolved, and only direct pointers have a pointee. -/
def Members.targetsCovered (ms : Members) : Bool :=
  (List.finRange ms.count).all fun i =>
    let f := ms.field i
    f.pointers.info != .unknown && f.pointee?.isSome == (f.pointers.info == .direct)

theorem aggregate_targets (r : Aggregate) : (membersOf r).targetsCovered := by
  cases r <;> rename_i s <;> cases s <;> decide +kernel

theorem v35103_targets (v : V35103.Variant) : (membersOf v).targetsCovered := by
  cases v <;> decide +kernel

theorem v35300_targets (v : V35300.Variant) : (membersOf v).targetsCovered := by
  cases v <;> decide +kernel

theorem alias_targets (a : Alias) : a.atom.pointee?.isSome = (a.atom.info == .direct) := by
  cases a <;> decide +kernel

end Silmaril.SqliteABI.Reflection
