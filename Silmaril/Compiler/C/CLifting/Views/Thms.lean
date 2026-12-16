module

public import Silmaril.Compiler.C.CLifting.Views.Layout
public import Silmaril.Compiler.C.CLifting.Views.Machine
public import Silmaril.Compiler.C.CLifting.Views.MLIR

/-! # Source-checked types for the typed and void-pointer dialects -/

public section
namespace Silmaril.Compiler.C.CLifting.Views
open Cerberus.Ail SSA.SimpleProfiles
open SSA.SQLite.CallsABI.Nominal (LocalTy void_local void_wf void_env void_decl)

theorem query_types (q : Query) : bodyTypes? q.ail = some [.atom .i32] := by cases q <;> rfl

theorem length_types : bodyTypes? lengthAil =
    some [.atom .i32, .i1, .atom (.ptr "sqlite3_str"), .record "sqlite3_str"] := by decide +kernel

theorem size_types : bodyTypes? sizeAil = some [.atom (.ptr "MemJournal"), .atom (.ptr "sqlite3_file"),
    .atom .i64, .atom (.ptr "sqlite_int64"), .record "FilePoint", .record "MemJournal", .atom .i32] :=
  by decide +kernel

theorem enter_types : bodyTypes? mutexAil = some [.atom .i32, .atom (.fnptr "pthread_mutex_lock"),
    .atom (.ptr "pthread_mutex_t"), .record "pthread_mutex_t", .record "sqlite3_mutex",
    .atom (.ptr "sqlite3_mutex")] := by decide +kernel

theorem query_checked (q : Query) : Checked (query q) q.ail := by
  refine ⟨Signatures.query_matches q, ⟨(Signatures.query_matches q).1, rfl⟩, ?_⟩
  rw [query_types]; rfl

theorem length_checked : Checked length lengthAil := by
  refine ⟨Signatures.length_matches, by decide +kernel, ?_⟩
  rw [length_types]; decide +kernel

theorem size_checked : Checked size sizeAil := by
  refine ⟨⟨by decide +kernel, Signatures.size_matches.2⟩, by decide +kernel, ?_⟩
  rw [size_types]; decide +kernel

theorem enter_checked : Checked enter mutexAil := by
  refine ⟨⟨by decide +kernel, Signatures.enter_matches.2⟩, by decide +kernel, ?_⟩
  rw [enter_types]; decide +kernel

theorem Checked.void {a : TypedProgram} {d : SSA.SQLite.CallsABI.Nominal.Dialect}
    (ok : Checked d a) : d.body.voidPtr.WF ∧ d.body.voidPtr.self.erase = d.body.self.erase ∧
      d.body.voidPtr.eraseEnv = d.body.eraseEnv ∧
      (bodyTypes? a).any (fun ts => ts.all (fun t => d.allows .voidPtr t.voidPtr)) := by
  refine ⟨void_wf ok.1.1, void_decl _, void_env _, ?_⟩
  obtain ⟨ts, eq, hs⟩ := (Option.any_eq_true _ _).mp ok.2.2
  exact (Option.any_eq_true _ _).mpr ⟨ts, eq, List.all_eq_true.mpr fun t ht => void_local (List.all_eq_true.mp hs t ht)⟩

end Silmaril.Compiler.C.CLifting.Views
