module

import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.Execution
import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.Forward

/-! Kernel-checked regressions for whole-body admission and packet
reconstruction. The object table here is a synthetic snapshot. -/

namespace Silmaril.MLIR.SQLite.Nominal.Functions.Checks

open Silmaril.SSA.SimpleProfiles.Nominal (Schema lengthSpec)
open Silmaril.SSA.SQLite.CallsABI.Nominal (DataPtr PtrContext)

-- The snapshot, predicate, projected member and ignored status are
-- visible even though none of them appears in its caller's prototype.
example : bindings .typed size.code.entry.body = [.atom .i64, .atom .i32] ∧
    bindings .typed length.code.entry.body = [.atom .i32, .i1] ∧
    bindings .typed enter.code.entry.body = [.atom (.ptr "pthread_mutex_t"), .atom .i32] ∧
    bindings .voidPtr enter.voidPtr.code.entry.body = [.atom (.ptr "void"), .atom .i32] :=
  by decide +kernel

-- A void-only check cannot detect deletion of the member projection.
private def skipMember : Body (SSA.SimpleProfiles.Nominal.enter.opaque .calls) [i64] [] :=
  .effect (.invoke SSA.SQLite.CallsABI.Nominal.Examples.site) (.cons .here .nil) (.yield .nil)

example : ¬bodyOK false .typed [.atom (.ptr "sqlite3_mutex")] [] skipMember ∧
    bodyOK false .voidPtr [.atom (.ptr "void")] [] skipMember := by decide +kernel

-- The resolved null branch returns in two blocks without a load.
example : run (length.voidPtr.specialize (.cons 0 .nil)).code 2 (.cons 0 .nil) =
    .done (some (.cons 0 .nil)) := rfl

private def dead (s : Schema) : Body (s.opaque .pure) [] [i32] :=
  .arith (w := i64) (.constant 99)
    (.arith (w := i32) (.constant 3054001) (.yield (.cons .here .nil)))

private def extra : Schema :=
  { SSA.SimpleProfiles.Nominal.version with
    spec := { SSA.SimpleProfiles.Nominal.version.spec with types := [.i32, .i64] } }

-- The return bits, prototype and even the list of callees are unchanged.
example : extra.WF ∧ extra.spec.self = SSA.SimpleProfiles.Nominal.version.spec.self ∧
    bodyOK false .typed [] [.atom .i32] (dead extra) ∧
    ¬bodyOK false .typed [] [.atom .i32] (dead SSA.SimpleProfiles.Nominal.version) ∧
    ¬bodyOK false .voidPtr [] [.atom .i32] (dead SSA.SimpleProfiles.Nominal.version) :=
  by decide +kernel

-- Removing the predicate rejects the real entry even for a null input.
example : ¬ BlockOK false .typed length.params [.atom (.ptr "sqlite3_str")]
    length.entryOut length.code.entry := by decide +kernel

-- Both edges must be well typed. The second slot has the same width.
private def branch : CF.Terminator (Label .ptr) [] [MLIR.Pure.i1, i64, i64] :=
  .condBr .here ⟨.join, .cons (.there .here) .nil⟩ ⟨.join, .cons (.there (.there .here)) .nil⟩

private def labels : Tags (Label .ptr)
  | _, .join => [.atom (.ptr "MemJournal")]
  | _, .read => []

private def operands : Scope := [.i1, .atom (.ptr "MemJournal"), .atom (.ptr "sqlite_int64")]

example : ¬termOK labels operands [] branch ∧
    termOK (projectTags labels) (projectScope operands) [] branch := by decide +kernel

-- A zero mask still cannot reinterpret a pointer as an integer.
private def masked : Body (SSA.SimpleProfiles.Nominal.fileSize.opaque .mem) [i64] [i64] :=
  .mask .here 0 (.yield (.cons .here .nil))

example : ¬bodyOK false .voidPtr [.atom (.ptr "void")] [.atom .i64] masked :=
  by decide +kernel

-- A synthetic reload of the journal's output cell after the write.
-- A write-only grant and a partial read grant both reject forwarding.
open Silmaril.SSA.SimpleProfiles.Nominal (sizeOut) in
example :
    let addr : Arith.Var [i64, i64] i64 := .here
    let val : Arith.Var [i64, i64] i64 := .there .here
    let check := forwardCell? sizeOut addr val (.cons 64 (.cons 42 .nil))
    bodyOK false .typed [.atom (.ptr "sqlite_int64"), .atom .i64] [.atom .i64] (reload sizeOut addr val) ∧
      (check ⟨[⟨64, 8⟩], [⟨64, 8⟩]⟩).isSome ∧
      (check ⟨[], [⟨64, 8⟩]⟩).isNone ∧ (check ⟨[⟨64, 7⟩], [⟨64, 8⟩]⟩).isNone :=
  by decide +kernel

private def ctx : PtrContext Nat where
  live space id := if space = 0 ∧ id = 3 then some ⟨64, 64⟩ else none
  objectAt _ _ tag _ := tag == "sqlite3_str"
  readable _ _ _ := true
  writable _ _ _ := false

private def p : DataPtr Nat "void" := ⟨64, some ⟨3, 0⟩, lengthSpec⟩

private def accepted (packet : DataPtr Nat "void") : Bool :=
  (lengthVoid ctx packet ⟨[⟨88, 8⟩], []⟩ (fun _ => 0)).isSome

example : accepted p ∧ accepted ⟨0, none, lengthSpec⟩ ∧
    ¬accepted { p with origin := none } ∧
    ¬accepted { p with bits := 65, origin := some ⟨3, 1⟩ } ∧
    ¬accepted { p with origin := some ⟨4, 0⟩ } ∧
    ¬accepted { p with metadata := { lengthSpec with space := 1 } } ∧
    ¬accepted { p with metadata := { lengthSpec with read := false } } ∧
    ¬accepted ⟨0, none, { lengthSpec with nullable := false }⟩ :=
  by decide +kernel

-- Object permission and byte grants are independent.
example :
    (lengthVoid { ctx with readable := fun _ _ _ => false } p ⟨[⟨88, 8⟩], []⟩ (fun _ => 0)).isNone ∧
    (lengthVoid ctx p ⟨[], []⟩ (fun _ => 0)).isNone :=
  by decide +kernel

end Silmaril.MLIR.SQLite.Nominal.Functions.Checks
