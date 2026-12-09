module

public import Silmaril.X86.SqliteGetters.Guarded.Stock35401.Recipes
public import Silmaril.X86.SqliteGetters.Guarded.Stock35401.Field.Thms
import Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401

/-! Actual final-ELF extents with kernel-checked recipe gates. -/

@[expose] public section

namespace Silmaril.X86.SqliteGetters.Guarded.Stock35401

def gcc_sqlite3_stmt_readonly_body : Body := ⟨0x27470, [0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x85, 0xff, 0x74, 0x0d, 0x0f, 0xb6, 0x87, 0xc8, 0x00, 0x00, 0x00, 0xc0, 0xe8, 0x06, 0x83, 0xe0, 0x01, 0xc3]⟩

theorem gcc_sqlite3_stmt_readonly_observation : FieldQuery.stmtReadonly.Executes .gcc gcc_sqlite3_stmt_readonly_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.stmtReadonlyExecutes .gcc (by decide +kernel)

theorem gcc_sqlite3_stmt_readonly : Query.stmtReadonly.Correct .gcc gcc_sqlite3_stmt_readonly_body :=
  FieldQuery.stmtReadonly.correct gcc_sqlite3_stmt_readonly_observation

def gcc_sqlite3_stmt_isexplain_body : Body := ⟨0x27490, [0x31, 0xc0, 0x48, 0x85, 0xff, 0x74, 0x0d, 0x0f, 0xb6, 0x87, 0xc8, 0x00, 0x00, 0x00, 0xc0, 0xe8, 0x02, 0x83, 0xe0, 0x03, 0xc3]⟩

theorem gcc_sqlite3_stmt_isexplain_observation : FieldQuery.stmtIsExplain.Executes .gcc gcc_sqlite3_stmt_isexplain_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.stmtIsExplainExecutes .gcc (by decide +kernel)

theorem gcc_sqlite3_stmt_isexplain : Query.stmtIsExplain.Correct .gcc gcc_sqlite3_stmt_isexplain_body :=
  FieldQuery.stmtIsExplain.correct gcc_sqlite3_stmt_isexplain_observation

def gcc_sqlite3_stmt_busy_body : Body := ⟨0x274b0, [0x31, 0xc0, 0x48, 0x85, 0xff, 0x74, 0x0c, 0x31, 0xc0, 0x80, 0xbf, 0xc7, 0x00, 0x00, 0x00, 0x02, 0x0f, 0x94, 0xc0, 0xc3]⟩

theorem gcc_sqlite3_stmt_busy : Query.stmtBusy.Correct .gcc gcc_sqlite3_stmt_busy_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.stmtBusySound .gcc (by decide +kernel)

def gcc_sqlite3_bind_parameter_count_body : Body := ⟨0x27320, [0x31, 0xc0, 0x48, 0x85, 0xff, 0x74, 0x04, 0x0f, 0xbf, 0x47, 0x20, 0xc3]⟩

theorem gcc_sqlite3_bind_parameter_count : Query.bindParameterCount.Correct .gcc gcc_sqlite3_bind_parameter_count_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.bindParameterCountSound .gcc (by decide +kernel)

def gcc_sqlite3_value_subtype_body : Body := ⟨0x26d60, [0x31, 0xc0, 0xf6, 0x47, 0x15, 0x08, 0x74, 0x04, 0x0f, 0xb6, 0x47, 0x17, 0xc3]⟩

theorem gcc_sqlite3_value_subtype : Query.valueSubtype.Correct .gcc gcc_sqlite3_value_subtype_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.valueSubtypeSound .gcc (by decide +kernel)

def gcc_sqlite3_value_frombind_body : Body := ⟨0x26e10, [0x0f, 0xb6, 0x47, 0x14, 0xc0, 0xe8, 0x06, 0x83, 0xe0, 0x01, 0xc3]⟩

theorem gcc_sqlite3_value_frombind_observation : FieldQuery.valueFromBind.Executes .gcc gcc_sqlite3_value_frombind_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.valueFromBindExecutes .gcc (by decide +kernel)

theorem gcc_sqlite3_value_frombind : Query.valueFromBind.Correct .gcc gcc_sqlite3_value_frombind_body :=
  FieldQuery.valueFromBind.correct gcc_sqlite3_value_frombind_observation

def gcc_sqlite3_value_nochange_body : Body := ⟨0x26df0, [0x0f, 0xb7, 0x47, 0x14, 0xf7, 0xd0, 0x66, 0xa9, 0x01, 0x04, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3]⟩

theorem gcc_sqlite3_value_nochange_observation : FieldQuery.valueNoChange.Executes .gcc gcc_sqlite3_value_nochange_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.valueNoChangeExecutes .gcc (by decide +kernel)

theorem gcc_sqlite3_value_nochange : Query.valueNoChange.Correct .gcc gcc_sqlite3_value_nochange_body :=
  FieldQuery.valueNoChange.correct gcc_sqlite3_value_nochange_observation

def clang_sqlite3_stmt_readonly_body : Body := ⟨0x1aae0, [0x48, 0x85, 0xff, 0x74, 0x0d, 0x8b, 0x87, 0xc8, 0x00, 0x00, 0x00, 0xc1, 0xe8, 0x06, 0x83, 0xe0, 0x01, 0xc3, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]⟩

theorem clang_sqlite3_stmt_readonly_observation : FieldQuery.stmtReadonly.Executes .clang clang_sqlite3_stmt_readonly_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.stmtReadonlyExecutes .clang (by decide +kernel)

theorem clang_sqlite3_stmt_readonly : Query.stmtReadonly.Correct .clang clang_sqlite3_stmt_readonly_body :=
  FieldQuery.stmtReadonly.correct clang_sqlite3_stmt_readonly_observation

def clang_sqlite3_stmt_isexplain_body : Body := ⟨0x1ab00, [0x48, 0x85, 0xff, 0x74, 0x0d, 0x8b, 0x87, 0xc8, 0x00, 0x00, 0x00, 0xc1, 0xe8, 0x02, 0x83, 0xe0, 0x03, 0xc3, 0x31, 0xc0, 0xc3]⟩

theorem clang_sqlite3_stmt_isexplain_observation : FieldQuery.stmtIsExplain.Executes .clang clang_sqlite3_stmt_isexplain_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.stmtIsExplainExecutes .clang (by decide +kernel)

theorem clang_sqlite3_stmt_isexplain : Query.stmtIsExplain.Correct .clang clang_sqlite3_stmt_isexplain_body :=
  FieldQuery.stmtIsExplain.correct clang_sqlite3_stmt_isexplain_observation

def clang_sqlite3_stmt_busy_body : Body := ⟨0x1ac20, [0x31, 0xc0, 0x48, 0x85, 0xff, 0x74, 0x0a, 0x80, 0xbf, 0xc7, 0x00, 0x00, 0x00, 0x02, 0x0f, 0x94, 0xc0, 0xc3]⟩

theorem clang_sqlite3_stmt_busy : Query.stmtBusy.Correct .clang clang_sqlite3_stmt_busy_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.stmtBusySound .clang (by decide +kernel)

def clang_sqlite3_bind_parameter_count_body : Body := ⟨0x1a8d0, [0x48, 0x85, 0xff, 0x74, 0x05, 0x0f, 0xbf, 0x47, 0x20, 0xc3, 0x31, 0xc0, 0xc3]⟩

theorem clang_sqlite3_bind_parameter_count : Query.bindParameterCount.Correct .clang clang_sqlite3_bind_parameter_count_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.bindParameterCountSound .clang (by decide +kernel)

def clang_sqlite3_value_subtype_body : Body := ⟨0x17e50, [0x31, 0xc0, 0xf6, 0x47, 0x15, 0x08, 0x74, 0x04, 0x0f, 0xb6, 0x47, 0x17, 0xc3]⟩

theorem clang_sqlite3_value_subtype : Query.valueSubtype.Correct .clang clang_sqlite3_value_subtype_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.valueSubtypeSound .clang (by decide +kernel)

def clang_sqlite3_value_frombind_body : Body := ⟨0x17fb0, [0x8b, 0x47, 0x14, 0xc1, 0xe8, 0x06, 0x83, 0xe0, 0x01, 0xc3]⟩

theorem clang_sqlite3_value_frombind_observation : FieldQuery.valueFromBind.Executes .clang clang_sqlite3_value_frombind_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.valueFromBindExecutes .clang (by decide +kernel)

theorem clang_sqlite3_value_frombind : Query.valueFromBind.Correct .clang clang_sqlite3_value_frombind_body :=
  FieldQuery.valueFromBind.correct clang_sqlite3_value_frombind_observation

def clang_sqlite3_value_nochange_body : Body := ⟨0x17f90, [0x8b, 0x4f, 0x14, 0xf7, 0xd1, 0x31, 0xc0, 0xf7, 0xc1, 0x01, 0x04, 0x00, 0x00, 0x0f, 0x94, 0xc0, 0xc3]⟩

theorem clang_sqlite3_value_nochange_observation : FieldQuery.valueNoChange.Executes .clang clang_sqlite3_value_nochange_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.valueNoChangeExecutes .clang (by decide +kernel)

theorem clang_sqlite3_value_nochange : Query.valueNoChange.Correct .clang clang_sqlite3_value_nochange_body :=
  FieldQuery.valueNoChange.correct clang_sqlite3_value_nochange_observation

theorem stmtReadonly_both : Query.stmtReadonly.Agree gcc_sqlite3_stmt_readonly_body clang_sqlite3_stmt_readonly_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.agree gcc_sqlite3_stmt_readonly clang_sqlite3_stmt_readonly

theorem stmtIsExplain_both : Query.stmtIsExplain.Agree gcc_sqlite3_stmt_isexplain_body clang_sqlite3_stmt_isexplain_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.agree gcc_sqlite3_stmt_isexplain clang_sqlite3_stmt_isexplain

theorem stmtBusy_both : Query.stmtBusy.Agree gcc_sqlite3_stmt_busy_body clang_sqlite3_stmt_busy_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.agree gcc_sqlite3_stmt_busy clang_sqlite3_stmt_busy

theorem bindParameterCount_both : Query.bindParameterCount.Agree gcc_sqlite3_bind_parameter_count_body clang_sqlite3_bind_parameter_count_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.agree gcc_sqlite3_bind_parameter_count clang_sqlite3_bind_parameter_count

theorem valueSubtype_both : Query.valueSubtype.Agree gcc_sqlite3_value_subtype_body clang_sqlite3_value_subtype_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.agree gcc_sqlite3_value_subtype clang_sqlite3_value_subtype

theorem valueFromBind_both : Query.valueFromBind.Agree gcc_sqlite3_value_frombind_body clang_sqlite3_value_frombind_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.agree gcc_sqlite3_value_frombind clang_sqlite3_value_frombind

theorem valueNoChange_both : Query.valueNoChange.Agree gcc_sqlite3_value_nochange_body clang_sqlite3_value_nochange_body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.agree gcc_sqlite3_value_nochange clang_sqlite3_value_nochange

end Silmaril.X86.SqliteGetters.Guarded.Stock35401
