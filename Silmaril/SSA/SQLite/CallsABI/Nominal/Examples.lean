module

public import Silmaril.SSA.SQLite.CallsABI.Nominal.Erase

/-! Selected SQLite 3.54.1 record members in the default x86-64 build.
Every omitted field is opaque. -/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI.Nominal.Examples

def lock : Decl := ⟨.foreign "pthread_mutex_lock", .sysv64,
  ⟨[.ptr "pthread_mutex_t"], some .i32⟩⟩

def enter : Body where
  types := [.ptr "sqlite3_mutex", .ptr "pthread_mutex_t", .i32]
  self := ⟨.local "pthreadMutexEnter", .sysv64, ⟨[.ptr "sqlite3_mutex"], none⟩⟩
  calls := [lock]

def site : Site enter := ⟨lock, by decide +kernel⟩

def sqliteMutexLayout : Record :=
  ⟨"sqlite3_mutex", ⟨40, 8⟩, [⟨"mutex", 0, .embedded "pthread_mutex_t"⟩]⟩

def mutexLayout : Record := ⟨"pthread_mutex_t", ⟨40, 8⟩, []⟩

theorem mutex_layout : layoutsOK enter.types [sqliteMutexLayout, mutexLayout] ∧
    sqliteMutexLayout.extent.contains mutexLayout.extent 0 := by decide +kernel

/-- Address of the embedded mutex, with the source allocation identity. -/
theorem first_field {Id : Type} {x : Location Id} {live : Id → Option Block} {block : Block}
    (root : x.within live block sqliteMutexLayout.extent) :
    (x.member 0).within live block mutexLayout.extent ∧
    ((x.member 0).pointer block "pthread_mutex_t").bits =
      (x.pointer block "sqlite3_mutex").bits :=
  ⟨(member_within "pthread_mutex_t" root mutex_layout.2).1, rfl⟩

/-- After projecting the member, the two call signatures have exactly
the same observable effects, including on a nonzero status. -/
theorem first_field_call {Id W E : Type} (x : Location Id) (block : Block)
    (m : CallsABI.Model W E) :
    (site.call m ((x.member 0).pointer block "pthread_mutex_t", ())).bind (fun _ => .ret ()) =
      CallsABI.pthreadMutexEnter m (x.pointer block "sqlite3_mutex").bits := by
  erw [erase_bind]
  rfl

def wrong : Decl := { lock with sig := ⟨[.ptr "sqlite3_mutex"], some .i32⟩ }

theorem erasure_does_not_reflect :
    wrong.erase = lock.erase ∧ ¬ Admits enter wrong ∧
    ¬ Body.WF { enter with calls := [wrong, lock] } ∧
    Ty.fnptr "callback" ≠ Ty.ptr "callback" ∧
    (Ty.fnptr "callback").erase = (Ty.ptr "callback").erase := by decide +kernel

def chunk : Record := ⟨"FileChunk", ⟨16, 8⟩, [⟨"pNext", 0, .scalar (.ptr "FileChunk")⟩]⟩
def journal : Record := ⟨"MemJournal", ⟨80, 8⟩, [⟨"pFirst", 16, .scalar (.ptr "FileChunk")⟩]⟩

theorem recursive_layout :
    layoutsOK [.ptr "MemJournal", .ptr "FileChunk"] [journal, chunk] ∧
    ¬ layoutsOK [.ptr "FileChunk"] [{ chunk with fields := [⟨"cycle", 0, .embedded "FileChunk"⟩] }] ∧
    ¬ layoutsOK [.ptr "FileChunk"] [{ chunk with fields := [⟨"pNext", 1, .scalar (.ptr "FileChunk")⟩] }] ∧
    ¬ layoutsOK [.ptr "MemJournal"] [journal, chunk] := by decide +kernel

def localTypes : Body := { enter with types := .f32 :: .f64 :: enter.types }

theorem local_floats :
    localTypes.WF ∧ ¬ (Sig.mk [.f32] none).WF localTypes.types ∧
    ¬ (Sig.mk [] (some .f64)).WF localTypes.types := by decide +kernel

/-- The call fragment *after* field address calculation. -/
def onField : Body := { enter with self := { enter.self with sig := ⟨[.ptr "pthread_mutex_t"], none⟩ } }
def onFieldSite : Site onField := ⟨lock, by decide +kernel⟩

def term : onField.Term (by decide +kernel) :=
  .let_ (onFieldSite.app (.var .z)) .unit

theorem erased_term : Body.eraseTerm term =
    .let_ (CallsABI.lockSite.app (.var .z)) .unit := by rfl

end Silmaril.SSA.SQLite.CallsABI.Nominal.Examples
