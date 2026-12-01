module

import Silmaril.Formats.Linux.Pagemap.WordBytes

namespace Silmaril.Formats.Linux.Pagemap

-- File bytes 16–39. The first requested word crosses the two leaves at byte 27.
private def source : KBytes :=
  .leaf 11 0x030201FFFFFFFFFFFFFFFF ++ .leaf 13 0x00000000000000000807060504

private def window : WordWindow := ⟨16, ⟨24, 16⟩⟩

example : WordBytes.parseArray .little id source window = .ok ⟨3, #[0x0807060504030201, 0]⟩ := rfl

example : WordBytes.parseArray .big id source window = .ok ⟨3, #[0x0102030405060708, 0]⟩ := rfl

example : WordBytes.parseList .big UInt64.toNat source window = .ok ⟨3, [0x0102030405060708, 0]⟩ := rfl

example : WordBytes.lookup .little id source window 3 = .ok (some 0x0807060504030201) := rfl

example : WordBytes.lookup .big id source window 4 = .ok (some 0) := rfl

example : WordBytes.lookup .big id source window 2 = .ok none := rfl
example : WordBytes.lookup .big id source window 5 = .ok none := rfl

-- The request is aligned in file coordinates, even when the source buffer starts at byte 23.
example : WordBytes.lookup .little id (.leaf 9 0x0807060504030201FF) ⟨23, ⟨24, 8⟩⟩ 3 =
    .ok (some 0x0807060504030201) := rfl

example : WordBytes.parseArray .little id source ⟨16, ⟨40, 0⟩⟩ = .ok ⟨5, #[]⟩ := rfl

example : WordBytes.lookup .little id source ⟨16, ⟨40, 0⟩⟩ 5 = .ok none := rfl

example : WordBytes.lookup .little id source ⟨16, ⟨25, 8⟩⟩ 0 =
    .error (.unalignedOffset 25) := rfl

example : WordBytes.parseList .big id source ⟨16, ⟨24, 9⟩⟩ = .error (.unalignedLength 9) := rfl

example : WordBytes.parseArray .big id (.leaf 9 0) (WordWindow.whole (.leaf 9 0) 16) =
    .error (.unalignedLength 9) := rfl

example : WordBytes.parseArray .little id source ⟨16, ⟨8, 8⟩⟩ = .error .outOfBounds := rfl
example : WordBytes.parseArray .little id source ⟨16, ⟨24, 24⟩⟩ = .error .outOfBounds := rfl
example : WordBytes.parseArray .little id source ⟨16, ⟨48, 0⟩⟩ = .error .outOfBounds := rfl

private def present (record : Nat) : Option Nat := if record = 0 then none else some record

example : (WordBytes.parseTree .big UInt64.toNat source window).map
    (fun table => (table.lookup 3, table.optionMap present 4, table.lookup 5)) =
    .ok (some 0x0102030405060708, none, none) := rfl

private def records : ListTable Nat := ⟨7, [11, 0, 13, 14, 15]⟩

example : (ArrayTable.ofList records).lookup 9 = some 13 := rfl

example : (TreeTable.ofList records).toList = records := rfl

example :
    let tree := TreeTable.ofList records
    (tree.lookup 6, tree.lookup 7, tree.lookup 9, tree.lookup 11, tree.lookup 12, tree.tree.height) =
      (none, some 11, some 13, some 15, none, 3) := rfl

example : (TreeTable.ofList records).optionMap present 8 = none := rfl

example : (TreeTable.ofList records).tree.height ≤ 3 := by decide +kernel

example : records.sparseEntries present = [(7, 11), (9, 13), (10, 14), (11, 15)] := rfl

end Silmaril.Formats.Linux.Pagemap
