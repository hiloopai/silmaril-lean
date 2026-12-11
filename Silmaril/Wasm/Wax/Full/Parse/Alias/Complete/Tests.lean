module

public import Silmaril.Wasm.Wax.Full.Parse.Alias.Complete.Thms
import Silmaril.Wasm.Wax.Full.Parse.Alias.Tests

namespace Silmaril.Wasm.Wax.Full.Parse.Alias.Complete.Tests

/-- Compact and spaced declarations in one module. No evaluation of `Lex.best`. -/
private theorem witness : ∃ ts, Source 0 ";type AZ=i32; type  B = i32 ;  ".toList ts
    [field "AZ" ⟨6,8⟩ ⟨1,13⟩, field "B" ⟨20,21⟩ ⟨14,29⟩] := by
  have b := Source.decl 13 1 1 1 1 1 ['B'] (by decide) (by simp) rfl rfl rfl rfl rfl
    (Source.eof 29 2)
  have a := Source.decl 1 0 0 0 0 0 ['A','Z'] (by decide) (by simp) rfl rfl rfl rfl rfl b
  exact ⟨_, Source.semi 0 0 a⟩

public theorem string_two : parseString ";type AZ=i32; type  B = i32 ;  " = .ok
    [field "AZ" ⟨6,8⟩ ⟨1,13⟩, field "B" ⟨20,21⟩ ⟨14,29⟩] := by
  obtain ⟨_, g⟩ := witness
  exact parseString_eq g

public theorem bytes_two : parseBytes ⟨#[59,116,121,112,101,32,65,90,61,105,51,50,59,
    32,116,121,112,101,32,32,66,32,61,32,105,51,50,32,59,32,32]⟩ = .ok
    [field "AZ" ⟨6,8⟩ ⟨1,13⟩, field "B" ⟨20,21⟩ ⟨14,29⟩] := by
  obtain ⟨_, g⟩ := witness
  exact parseBytes_eq g (by decide)

/-- The existing closed production error at EOF excludes every grammar derivation. -/
public theorem missing_terminator (ts : List LToken) (fs : Module Loc) :
    ¬ Source 0 "type A = i32".toList ts fs := by
  intro g
  have ok := parseString_eq g
  rw [parseString, Alias.Tests.unterminated] at ok
  cases ok

end Silmaril.Wasm.Wax.Full.Parse.Alias.Complete.Tests
