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

/-- A nested string with both raw UTF-8 and binary data, followed by a character.
The eight payload bytes come from nineteen source bytes including the quotes. -/
public theorem literals :
    parseString "#[if(A)]{#![S=\"π\\n\\xFF\\u{1F600}\"]}#![C='λ']" = .ok
    [⟨.conditional (.var ⟨"A",⟨5,6⟩⟩)
      ⟨[⟨.moduleAnnotation [⟨"S",some (.ofDesc (.string none [207,128,10,255,240,159,152,128])
          ⟨14,33⟩),none,⟨9,34⟩⟩],⟨9,34⟩⟩],⟨0,35⟩⟩ none,⟨0,35⟩⟩,
     ⟨.moduleAnnotation [⟨"C",some (.ofDesc (.char 'λ') ⟨40,44⟩),none,⟨35,45⟩⟩],⟨35,45⟩⟩] := by
  let g : IfGroup := ⟨⟨0,1⟩,⟨1,2⟩,⟨2,4⟩,⟨4,5⟩,⟨"A",⟨5,6⟩⟩,⟨6,7⟩,⟨7,8⟩,⟨8,9⟩,⟨34,35⟩⟩
  have s := WithLiterals.annotation (G := Simple) (x := "S") (a := ⟨9,10⟩) (b := ⟨10,11⟩)
    (c := ⟨11,12⟩) (d := ⟨12,13⟩) (e := ⟨13,14⟩) (l := ⟨14,33⟩) (z := ⟨33,34⟩)
    (.string [207,128,10,255,240,159,152,128])
  have c := WithLiterals.annotation (G := Simple) (x := "C") (a := ⟨35,36⟩) (b := ⟨36,37⟩)
    (c := ⟨37,38⟩) (d := ⟨38,39⟩) (e := ⟨39,40⟩) (l := ⟨40,44⟩) (z := ⟨44,45⟩) (.char 'λ')
  refine parseString_eq (withLiterals simple) ?_ (.single g (.plain s .nil) (.plain c .nil))
  refine .fixed (s := "#") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "[") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "if") (n := 2) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "(") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .ident (n := 1) (by decide) (by cbv) rfl ?_
  refine .fixed (s := ")") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "]") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "{") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "#") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "!") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "[") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .ident (n := 1) (by decide) (by cbv) rfl ?_
  refine .fixed (s := "=") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .quoted (j := 32) (.string (by cbv) ?_) ?_
  · refine .plain (c := 'π') rfl rfl ?_
    refine .escape rfl rfl .newline ?_
    refine .hex (a := 'F') (b := 'F') rfl rfl rfl rfl rfl rfl ?_
    exact .unicode (n := 5) (c := '😀') rfl rfl rfl (by cbv) (by decide) rfl rfl (.close rfl)
  refine .fixed (s := "]") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "}") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "#") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "!") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "[") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .ident (n := 1) (by decide) (by cbv) rfl ?_
  refine .fixed (s := "=") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .quoted (.plain (by cbv) rfl) ?_
  refine .fixed (s := "]") (n := 1) (by simp) (by decide) (by cbv) ?_
  exact .eof rfl (by cbv)

/-- Hex escapes in characters stop at the ASCII boundary. -/
public theorem charHex : parseBytes "#![C='\\x7f']".toUTF8 = .ok
    [⟨.moduleAnnotation [⟨"C",some (.ofDesc (.char '\x7f') ⟨5,11⟩),none,⟨0,12⟩⟩],⟨0,12⟩⟩] := by
  have c := WithLiterals.annotation (G := Simple) (x := "C") (a := ⟨0,1⟩) (b := ⟨1,2⟩)
    (c := ⟨2,3⟩) (d := ⟨3,4⟩) (e := ⟨4,5⟩) (l := ⟨5,11⟩) (z := ⟨11,12⟩) (.char '\x7f')
  refine parseBytes_eq (withLiterals simple) (bytes "#![C='\\x7f']") ?_ (.plain c .nil)
  refine .fixed (s := "#") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "!") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .fixed (s := "[") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .ident (n := 1) (by decide) (by cbv) rfl ?_
  refine .fixed (s := "=") (n := 1) (by simp) (by decide) (by cbv) ?_
  refine .quoted (.hex (a := '7') (b := 'f') (by cbv) rfl rfl (by decide)) ?_
  refine .fixed (s := "]") (n := 1) (by simp) (by decide) (by cbv) ?_
  exact .eof rfl (by cbv)

end Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields.Tests
