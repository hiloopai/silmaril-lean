module

public import Silmaril.Wasm.Wax.Full.Parse.Fields.Thms

/-! Closed applications of the field grammar. Computation checks only the local
lexical obligations. The leading comment uses four scalars but five bytes. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse.Fields

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

public theorem mixed : parseString "//π\n#[if(A)]{type X=Y;};#[else]{#![Z]}" = .ok
    [⟨.conditional (.var ⟨"A",⟨10,11⟩⟩)
      ⟨[⟨.typeAlias ⟨"X",⟨19,20⟩⟩ (.alias ⟨"Y",⟨21,22⟩⟩),⟨14,23⟩⟩],⟨5,24⟩⟩
      (some ⟨[⟨.moduleAnnotation [{name := "Z", value := none, guard := none, span := ⟨33,38⟩}],
        ⟨33,38⟩⟩],⟨25,39⟩⟩),⟨5,39⟩⟩] := by
  let g : IfGroup := ⟨⟨5,6⟩,⟨6,7⟩,⟨7,9⟩,⟨9,10⟩,⟨"A",⟨10,11⟩⟩,⟨11,12⟩,⟨12,13⟩,⟨13,14⟩,⟨23,24⟩⟩
  let e : ElseGroup := ⟨⟨25,26⟩,⟨26,27⟩,⟨27,31⟩,⟨31,32⟩,⟨32,33⟩,⟨38,39⟩⟩
  have a := Simple.alias (x := "X") (y := "Y") (a := ⟨14,18⟩) (b := ⟨19,20⟩)
    (c := ⟨20,21⟩) (d := ⟨21,22⟩) (e := ⟨22,23⟩)
  have z := Simple.annotation (x := "Z") (a := ⟨33,34⟩) (b := ⟨34,35⟩)
    (c := ⟨35,36⟩) (d := ⟨36,37⟩) (e := ⟨37,38⟩)
  refine parseString_eq simple ?_ (.pair g [⟨24,25⟩] e (.plain a .nil) (.plain z .nil) .nil)
  refine .skip (r := .lineComment) (n := 4) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "#") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "[") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "if") (n := 2) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "(") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .ident (n := 1) (by decide) (by cbv) rfl ?_
  refine .fixed (s := ")") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "]") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "{") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "type") (n := 4) (by simp) (by decide) (by cbv) ?_
  refine .skip (r := .white) (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .ident (n := 1) (by decide) (by cbv) rfl ?_
  refine .fixed (s := "=") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .ident (n := 1) (by decide) (by cbv) rfl ?_
  refine .fixed (s := ";") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "}") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := ";") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "#") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "[") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "else") (n := 4) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "]") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "{") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "#") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "!") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "[") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .ident (n := 1) (by decide) (by cbv) rfl ?_
  refine .fixed (s := "]") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "}") (n := 1) (by simp) (by decide) (by cbv) ?_
  exact .eof rfl (by cbv)

public theorem stray : parseBytes ";};".toUTF8 =
    .error ⟨⟨1,2⟩, "Expecting a module field or the end of the file."⟩ := by
  refine unexpected simple (.semi (l := ⟨0,1⟩) .nil) (t := ⟨.rbrace,⟨1,2⟩⟩)
    (rest := [⟨.semi,⟨2,3⟩⟩]) (bytes ";};") ?_ (by simp) rfl (by simp)
  refine .fixed (s := ";") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "}") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := ";") (n := 1) (by simp) (by decide) (by cbv) ?_
  exact .eof rfl (by cbv)

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields.Tests
