module

public import Silmaril.Wasm.Wax.Full.Parse.Alias.Thms

/-! Closed, kernel-checked regressions. `cbv` produces proof terms for the
lexical obligations on these inputs only. -/

namespace Silmaril.Wasm.Wax.Full.Parse.Alias.Tests

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
public theorem two_aliases : parseString ";;type A = i32; ; type B = i32;;" = .ok
    [field "A" ⟨7,8⟩ ⟨2,15⟩, field "B" ⟨23,24⟩ ⟨18,31⟩] := by
  have last := Source.semi 31 0 (Source.eof 32 0)
  have b := Source.decl 17 1 0 1 1 0 ['B'] (by decide) (by simp) rfl rfl rfl rfl rfl last
  have a := Source.decl 2 0 0 1 1 0 ['A'] (by decide) (by simp) rfl rfl rfl rfl rfl (Source.semi 15 1 b)
  apply parseString_of_winners (s := ";;type A = i32; ; type B = i32;;")
    (Source.semi 0 0 (Source.semi 1 0 a))
  simp [Winners, rule]
  cbv

-- Avoid reducing the Unicode tables during call-by-value evaluation.
@[local cbv_eval] private theorem valid_A : Lex.invalidIdentChar ['A'] = none := rfl
@[local cbv_eval] private theorem valid_i32 : Lex.invalidIdentChar ['i','3','2'] = none := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
public theorem unterminated : parseBytes "type A = i32".toUTF8 =
    .error ⟨⟨12,12⟩, "Expecting ';'."⟩ := by
  have h : lex "type A = i32".toUTF8 = .ok
      #[⟨.type_, ⟨0,4⟩⟩, ⟨.ident "A", ⟨5,6⟩⟩, ⟨.equal, ⟨7,8⟩⟩,
        ⟨.ident "i32", ⟨9,12⟩⟩, ⟨.eof, ⟨12,12⟩⟩] := by cbv
  simp only [parseBytes, h, missing_semi]

end Silmaril.Wasm.Wax.Full.Parse.Alias.Tests
