module
import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Integrity.PointerMap.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.Integrity.PointerMap.Defs

/-! Use the existing stock incremental-auto-vacuum image. Negative cases
change the submitted evidence, leaving the database bytes untouched. -/
namespace Silmaril.Formats.Sqlite.Integrity.PointerMap.Checks

private def file : Bytes := ⟨include_bytes "../Ownership/data/ptrmap.db"⟩

private def trees : List Ownership.TreeClaim :=
  [⟨1, []⟩, ⟨3, [7, 8, 9, 15]⟩, ⟨4, [5, 6, 11]⟩]

private def chains : List Ownership.ChainClaim :=
  ⟨4, [10]⟩ :: [12, 13, 14, 16, 17].map fun n => ⟨11, [n]⟩

-- Both interior roots have only leaf children. Use reverse order deliberately.
private def edges : Edges
  | 3 => [⟨3, 15⟩, ⟨3, 9⟩, ⟨3, 8⟩, ⟨3, 7⟩]
  | 4 => [⟨4, 11⟩, ⟨4, 6⟩, ⟨4, 5⟩]
  | _ => []

private def test (f : File.Image → Ownership.Claims → Bool) : Bool :=
  match File.parse? file with
  | none => false
  | some image => match File.freelist? image with
    | none => false
    | some free => f image ⟨trees, chains, .ofFile free⟩

#guard test fun image c =>
  Ownership.classify (.ofImage image) c == .unsupported .pointerMapEntries &&
    checkClaims image c edges == .ok ()

#guard test fun image c =>
  checkClaims image c (fun _ => []) == .error .links

#guard test fun image c =>
  let wrong : Edges := fun root =>
    if root == 4 then [⟨4, 11⟩, ⟨11, 6⟩, ⟨4, 5⟩] else edges root
  checkClaims image c wrong ==
    .error (.entry ⟨6, ⟨.btreeChild, 11⟩⟩ (some ⟨.btreeChild, 4⟩))

#guard test fun image c =>
  let wrong := { c with chains := ⟨3, [10]⟩ :: chains.tail }
  checkClaims image wrong edges ==
    .error (.entry ⟨10, ⟨.firstOverflow, 3⟩⟩ (some ⟨.firstOverflow, 4⟩))

#guard test fun image c =>
  let wrong := { c with chains := ⟨4, [10, 12]⟩ :: chains.drop 2 }
  checkClaims image wrong edges ==
    .error (.entry ⟨12, ⟨.nextOverflow, 10⟩⟩ (some ⟨.firstOverflow, 11⟩))

#guard test fun image c =>
  let wrong := { c with freelist := ⟨c.freelist.leaves, c.freelist.trunks⟩ }
  checkClaims image wrong edges == .error .freelist

#guard test fun image c =>
  let wrong := { c with trees := trees.tail }
  checkClaims image wrong edges == .error (.classification (.invalid [.neverUsed 1]))

#guard test fun image c =>
  let wrong := { c with trees := trees.take 2 ++ [⟨5, [4, 6, 11]⟩] }
  let links : Edges := fun r => if r == 5 then [⟨5, 4⟩, ⟨5, 6⟩, ⟨5, 11⟩] else edges r
  checkClaims image wrong links == .error (.largest 5 4)

#guard ¬Linked ⟨3, [4, 5]⟩ [⟨5, 4⟩, ⟨4, 5⟩]
#guard ¬Linked ⟨3, [4, 5]⟩ [⟨3, 4⟩, ⟨3, 4⟩]
#guard Linked ⟨3, [4, 5]⟩ [⟨3, 5⟩, ⟨5, 4⟩]

end Silmaril.Formats.Sqlite.Integrity.PointerMap.Checks
