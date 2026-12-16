module

public import Silmaril.Compiler.C.CLifting.Views.Packets
public import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.Execution

/-! Apply the shared C entry checks and run the whole, projected MLIR
function. The checker retains both effective views of each address. -/

@[expose] public section
namespace Silmaril.Compiler.C.MLIRSQLite.Packets

open CLifting.Views (pair? objects fileSpec journalSpec outputSpec mutexSpec lockSpec)
open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SQLite.CallsABI (Model Rel)
open Silmaril.SSA.SQLite.CallsABI.Nominal (PtrContext PtrSpec DataPtr reconstruct?)
open Silmaril.MLIR.SQLite.Nominal.Functions (size enter)

/-- Compare the *whole* operation dialect with the original C local
type and layout tables. The file and journal have distinct source
entry prototypes, so only their projected entry signatures must match. -/
def SourceFits (s : Nominal.Schema) (predicates : Bool)
    (d : SSA.SQLite.CallsABI.Nominal.Dialect) (v : SSA.SQLite.CallsABI.Nominal.View) : Prop :=
  s.spec.self.voidPtr = d.body.self.voidPtr ∧ s.spec.calls = d.body.calls ∧
    (predicates = true → d.allowI1 = true) ∧
    (∀ t ∈ (v.body s.spec).types, t ∈ (v.body d.body).types) ∧
    (∀ r ∈ s.records, r ∈ d.layouts)
  deriving Decidable

abbrev Return := Option (MLIR.Arith.Env [MLIR.SQLite.i32])

def encode (r : BitVec 32 × Heap) : Return × Heap := (some (.cons r.1 .nil), r.2)

/-- The public file argument and the journal view require separate
effective-type evidence at the same location. -/
def sizeVoid (ctx : PtrContext Nat) (file : DataPtr Nat "void") (journal : PtrSpec)
    (out : DataPtr Nat "void") (g : Grants) (h : Heap) : Option (Return × Heap) := do
  let (_, j) ← pair? CLifting.Views.size Nominal.fileSize.locals ctx fileSpec journalSpec file journal
  let y ← reconstruct? Nominal.fileSize.locals ctx outputSpec out
  let os := objects Nominal.fileSize ctx journalSpec outputSpec j.val.voidPtr out
  Nominal.runMemory os g (MLIR.SQLite.run size.voidPtr.code 1 (.cons j.val.bits (.cons y.val.bits .nil))) h

/-- Validate both objects in the incoming world. The MLIR projection
instruction checks their identity before requesting the helper. -/
def enterVoid {W E : Type} (ctx : W → PtrContext Nat) (m : Model W E)
    (p : DataPtr Nat "void") (field : PtrSpec) : Rel W E Unit := fun w tr _ w' =>
  match pair? Nominal.enter.locals Nominal.enter.locals (ctx w) mutexSpec lockSpec p field with
  | none => False
  | some (parent, member) =>
    let os := fun before => objects Nominal.enter (ctx before) mutexSpec lockSpec
      parent.val.voidPtr member.val.voidPtr
    Nominal.runHelpers os m (MLIR.SQLite.run enter.voidPtr.code 1 (.cons parent.val.bits .nil))
      w tr (some .nil) w'

end Silmaril.Compiler.C.MLIRSQLite.Packets
