module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Syntax
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Examples

/-! Body-only predicates and checked void-pointer recovery. -/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.Nominal.Views

def dialect : Dialect where
  body := { Examples.localTypes with
    types := .ptr "sqlite3_str" :: .fnptr "xMutexEnter" :: Examples.localTypes.types }
  layouts := [Examples.sqliteMutexLayout, Examples.mutexLayout]
  allowI1 := true

theorem allowed_locals :
    dialect.WF ∧ dialect.allows .typed (.atom (.ptr "sqlite3_str")) ∧
    ¬ dialect.allows .typed (.record "sqlite3_str") ∧
    dialect.allows .voidPtr (.record "sqlite3_mutex") ∧ dialect.allows .voidPtr .i1 ∧
    dialect.allows .voidPtr (.atom .f64) ∧ dialect.allows .voidPtr (.atom (.fnptr "xMutexEnter")) ∧
    ¬ dialect.allows .voidPtr (.atom (.ptr "sqlite3_mutex")) ∧
    ¬ ({ dialect with allowI1 := false } : Dialect).allows .typed .i1 := by decide +kernel

/-- A type-checking example in which i1 occurs only as a let-bound value.
This primitive has no assigned implementation. -/
def ops : dialect.PureOps where
  Op := Unit
  src _ := .unit
  trg _ := .base ⟨.i1, by decide +kernel⟩

def localPredicate : dialect.Term allowed_locals.1 ops .typed :=
  .let_ (@_root_.SSA.Tm.pop (dialect.iterSig ops .typed) _ _ () .unit) .unit

theorem projected_predicate : Dialect.voidTerm localPredicate =
    .let_ (@_root_.SSA.Tm.pop (dialect.iterSig ops .voidPtr) _ _ () .unit) .unit := rfl

/-- The projected table alone loses a source distinction. -/
theorem source_check_required :
    Admits Examples.enter.voidPtr Examples.wrong.voidPtr ∧ ¬ Admits Examples.enter Examples.wrong :=
  by decide +kernel

def spec : PtrSpec := ⟨"pthread_mutex_t", 0, ⟨40, 8⟩, false, true, true⟩

/-- Snapshot with one live allocation and one approved embedded object. -/
def ctx : PtrContext Nat where
  live space id := if space = 0 ∧ id = 5 then some ⟨8192, 64⟩ else none
  objectAt _ x t size := x.offset == 0 && t == spec.tag && size == spec.extent
  readable _ _ _ := true
  writable _ _ _ := true

def value : DataPtr Nat spec.tag := ⟨8192, some ⟨5, 0⟩, spec⟩

theorem recovered :
    reconstruct? dialect ctx spec value.voidPtr = some ⟨value, by decide +kernel⟩ :=
  pointer_roundtrip _ _ _ _ _

/-- The recovered embedded object is usable at the original typed
lock site. No provider return or lock success is assumed here. -/
theorem use_lock {W E : Type} (m : CallsABI.Model W E) :
    useVoid dialect ctx spec value.voidPtr (fun q =>
      (Examples.site.call m (q.val.value, ())).bind (fun _ => .ret ())) =
      CallsABI.pthreadMutexEnter m 8192 := by
  rw [use_void dialect ctx spec value (by decide +kernel)]
  erw [erase_bind]
  rfl

theorem rejects_missing_or_stale :
    (reconstruct? dialect ctx spec { value.voidPtr with origin := none }).isNone ∧
    (reconstruct? dialect ctx spec { value.voidPtr with origin := some ⟨6, 0⟩ }).isNone ∧
    (reconstruct? dialect { ctx with live := fun _ _ => none } spec value.voidPtr).isNone ∧
    (reconstruct? dialect { ctx with writable := fun _ _ _ => false } spec value.voidPtr).isNone :=
  by decide +kernel

theorem rejects_changed_descriptor :
    (reconstruct? dialect ctx { spec with tag := "sqlite3_mutex" } value.voidPtr).isNone ∧
    (reconstruct? dialect ctx { spec with space := 1 } value.voidPtr).isNone ∧
    (reconstruct? dialect ctx { spec with write := false } value.voidPtr).isNone :=
  by decide +kernel

/-- Even if the object oracle approves the view, the span and alignment
checks independently reject these addresses. -/
theorem rejects_bad_address :
    let permissive := { ctx with objectAt := fun _ _ _ _ => true }
    (reconstruct? dialect permissive spec ⟨8193, some ⟨5, 1⟩, spec⟩).isNone ∧
    (reconstruct? dialect permissive spec ⟨8224, some ⟨5, 32⟩, spec⟩).isNone ∧
    (reconstruct? dialect permissive spec ⟨8200, some ⟨5, 0⟩, spec⟩).isNone :=
  by decide +kernel

theorem nullable_guard :
    let nullable := { spec with nullable := true }
    (reconstruct? dialect ctx nullable ⟨0, none, nullable⟩).isSome ∧
    (reconstruct? dialect ctx spec ⟨0, none, spec⟩).isNone ∧
    (reconstruct? dialect ctx nullable ⟨1, none, nullable⟩).isNone :=
  by decide +kernel

end Silmaril.SSA.SQLite.CallsABI.Nominal.Views
