module

public import NinjaImport
public import Silmaril.Machine.BNIL.Integration.Defs

open Silmaril.Machine.BNIL Ninja Silmaril.Machine.BNIL.Integration

deriving instance DecidableEq for Scalar, Instruction, Exit, Basic, Routine

@[expose] public section

namespace BnilVarint.Integration

/-- All six objects come from running the checked frontend on the same export. -/
abbrev Checked (root : Lean.Json) (ll ml hl : Lift)
    (llProgram mlProgram hlProgram : Program) : Prop :=
  checkedImport .llil root = .ok (ll, llProgram) ∧
    checkedImport .mlilSSA root = .ok (ml, mlProgram) ∧
    checkedImport .hlilSSA root = .ok (hl, hlProgram)

/-- Proof fields are erased at runtime. Successful replay supplies precisely
the import and syntax premises used in the agreement theorems. -/
structure Certificate (root : Lean.Json) where
  ll : Lift
  ml : Lift
  hl : Lift
  llProgram : Program
  mlProgram : Program
  hlProgram : Program
  checked : Checked root ll ml hl llProgram mlProgram hlProgram
  len : LengthLinked ll ml hl
  put : PutLinked ll ml hl

def check (root : Lean.Json) : Except String (Certificate root) :=
  match ha : checkedImport .llil root with
  | .error msg => .error msg
  | .ok (ll, llProgram) =>
    match hb : checkedImport .mlilSSA root with
    | .error msg => .error msg
    | .ok (ml, mlProgram) =>
      match hd : checkedImport .hlilSSA root with
      | .error msg => .error msg
      | .ok (hl, hlProgram) =>
        if len : LengthLinked ll ml hl then
          if put : PutLinked ll ml hl then
            .ok ⟨ll, ml, hl, llProgram, mlProgram, hlProgram, ⟨ha, hb, hd⟩, len, put⟩
          else .error "short put certificate mismatch"
        else .error "length certificate mismatch"

end BnilVarint.Integration
