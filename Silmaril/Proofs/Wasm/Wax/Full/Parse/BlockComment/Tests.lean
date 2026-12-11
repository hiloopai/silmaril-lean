module

public import Silmaril.Wasm.Wax.Full.Parse.BlockComment.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse.Fields
open Silmaril.Wasm.Wax.Full.Parse.BlockComment

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- An isolated star immediately before the close is a single scalar. -/
private theorem nested : Closes 0 "π/*🦊*/**/".toList :=
  .scalar (by decide) (by decide) (.push (.scalar (by decide) (by decide)
    (.pop (.scalar (by decide) (by decide) .last))))

public theorem field : parseString "#![/*π/*🦊*/**/Z]/**/" = .ok
    [⟨.moduleAnnotation [{name := "Z", value := none, guard := none, span := ⟨0,20⟩}],
      ⟨0,20⟩⟩] := by
  have z := Simple.annotation (x := "Z") (a := ⟨0,1⟩) (b := ⟨1,2⟩)
    (c := ⟨2,3⟩) (d := ⟨18,19⟩) (e := ⟨19,20⟩)
  refine Parse.BlockComment.parseString_eq simple ?_ (by cbv) (.plain z .nil)
  refine .emit (j := 1) (by decide) (by simp) (by cbv) ?_
  refine .emit (j := 2) (by decide) (by simp) (by cbv) ?_
  refine .emit (j := 3) (by decide) (by simp) (by cbv) ?_
  refine .block (tail := "Z]/**/".toList) nested rfl ?_
  refine .emit (j := 15) (by decide) (by simp) (by cbv) ?_
  refine .emit (j := 16) (by decide) (by simp) (by cbv) ?_
  exact .block (tail := []) .last rfl .done

/-- Only the inner comment closes. There are eight scalars and nine bytes. -/
public theorem unclosed : parseBytes ";/*π/**/".toUTF8 =
    .error ⟨⟨9,9⟩, "Malformed comment."⟩ := by
  refine parseBytes_error (bytes ";/*π/**/") (i := 1) (xs := [⟨.semi,⟨0,1⟩⟩])
    (rest := "π/**/".toList) (.emit (by decide) (by simp) (by cbv) .done) rfl ?_
  have err := (error_iff (src := source "π/**/".toList) (i := 0) (d := 0)
    0 (Nat.zero_le _)).mp (by cbv)
  simpa [source] using err

/-- Quotes inside a comment do not shield the nested opener. -/
public theorem quotedOpener : parseString "/*\"/*\"*/" =
    .error ⟨⟨8,8⟩, "Malformed comment."⟩ := by cbv

/-- The star consumed by the nested opener cannot also start a close. -/
public theorem overlap : parseBytes "/*/*/".toUTF8 =
    .error ⟨⟨5,5⟩, "Malformed comment."⟩ := by cbv

end Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment.Tests
