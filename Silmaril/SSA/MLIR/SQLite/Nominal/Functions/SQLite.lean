module

public import Silmaril.SSA.MLIR.SQLite.Nominal.Functions.Thms
public import Silmaril.SSA.SimpleProfiles.Nominal.Thms

/-! Whole-function examples over the four shared SQLite 3.54.1 schemas.
The journal input is the checked MemJournal view after the file downcast. -/

@[expose] public section
namespace Silmaril.MLIR.SQLite.Nominal.Functions

open Silmaril.SSA.SimpleProfiles.Nominal (Op versionProgram lengthProgram fileProgram enterProgram
  nChar endpoint sizeOut mutex)
open Silmaril.SSA.SQLite.CallsABI.Nominal.Examples (site)

abbrev NoLabels (_ : List Arith.Width) := Empty

def version : Function SSA.SimpleProfiles.Nominal.version .pure false .typed NoLabels where
  wellFormed := versionProgram.checked
  code := straight (.arith (w := i32) (.constant 3054001) (.yield (.cons .here .nil))) (.cons .here .nil)
  params _ l := nomatch l
  entryOut := [.atom .i32]
  blockOut _ l := nomatch l
  entry := by decide +kernel
  blocks l := nomatch l

/-- The entry predicate and the edge-carried i32 are local values.
Only the non-null branch can issue the checked nChar request. -/
def length : Function SSA.SimpleProfiles.Nominal.length .mem true .typed (Label .i32) where
  wellFormed := lengthProgram.checked
  code := {
    entry := ⟨.arith (w := i32) (.constant 0) (.isNull (.there .here)
        (.yield (.cons .here (.cons (.there .here) .nil)))),
      .condBr .here ⟨.join, .cons (.there .here) .nil⟩ ⟨.read, .nil⟩⟩
    block
      | .read => ⟨.effect (Op.read nChar) (.cons .here .nil) (.yield (.cons .here .nil)),
          .br ⟨.join, .cons .here .nil⟩⟩
      | .join => ⟨.yield (.cons .here .nil), .ret (.cons .here .nil)⟩ }
  params
    | _, .read => []
    | _, .join => [.atom .i32]
  entryOut := [.i1, .atom .i32]
  blockOut _ _ := [.atom .i32]
  entry := by decide +kernel
  blocks l := by cases l <;> decide +kernel

/-- The 64-bit snapshot is a local. Its sort is absent from the ABI
prototype. The read and write name distinct places in the shared schema. -/
def size : Function SSA.SimpleProfiles.Nominal.fileSize .mem false .typed NoLabels where
  wellFormed := fileProgram.checked
  code := straight
    (.effect (Op.read endpoint) (.cons .here .nil)
      (.effect (Op.write sizeOut) (.cons (.there (.there .here)) (.cons .here .nil))
        (.arith (w := i32) (.constant 0) (.yield (.cons .here .nil)))))
    (.cons .here .nil)
  params _ l := nomatch l
  entryOut := [.atom .i32]
  blockOut _ l := nomatch l
  entry := by decide +kernel
  blocks l := nomatch l

/-- First project the embedded field, then call the admitted helper.
The otherwise unused i32 return still needs a permitted sort. -/
def enter : Function SSA.SimpleProfiles.Nominal.enter .calls false .typed NoLabels where
  wellFormed := enterProgram.checked
  code := straight
    (.effect (Op.first mutex) (.cons .here .nil)
      (.effect (Op.invoke site) (.cons .here .nil) (.yield .nil))) .nil
  params _ l := nomatch l
  entryOut := []
  blockOut _ l := nomatch l
  entry := by decide +kernel
  blocks l := nomatch l

end Silmaril.MLIR.SQLite.Nominal.Functions
