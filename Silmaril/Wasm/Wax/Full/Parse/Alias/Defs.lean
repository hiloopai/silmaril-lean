module

public import Silmaril.Wasm.Wax.Full.Parse.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Parse.Alias

/-- Half-open byte spans. The alias covers `type` through the mandatory semicolon. -/
def field (name : String) (id whole : Loc) : Located (ModuleField Loc) :=
  ⟨.typeAlias ⟨name, id⟩ .i32, whole⟩

/-- Independent located token grammar, including exactly one final EOF. -/
inductive Tokens : List LToken → Module Loc → Prop where
  | eof {l : Loc} : Tokens [⟨.eof, l⟩] []
  | semi {ts fs l} : Tokens ts fs → Tokens (⟨.semi, l⟩ :: ts) fs
  | decl {ts fs a b c d e x} : Tokens ts fs → Tokens
      (⟨.type_, a⟩ :: ⟨.ident x, b⟩ :: ⟨.equal, c⟩ :: ⟨.ident "i32", d⟩ :: ⟨.semi, e⟩ :: ts)
      (field x b ⟨a.start, e.stop⟩ :: fs)

/-- Whitespace in this fragment is U+0020 only. -/
def spaces (n : Nat) : List Char := List.replicate n ' '

/-- Source derivations index the starting byte, characters, located terminals and ordered fields.
All characters are ASCII; the gap after `type` must separate two words. -/
inductive Source : Nat → List Char → List LToken → Module Loc → Prop where
  | eof (i w : Nat) : Source i (spaces w) [⟨.eof, ⟨i+w, i+w⟩⟩] []
  | semi {cs ts fs} (i w : Nat) : Source (i+w+1) cs ts fs →
      Source i (spaces w ++ ';' :: cs) (⟨.semi, ⟨i+w, i+w+1⟩⟩ :: ts) fs
  | decl {cs ts fs} (i w u v y z : Nat) (x : List Char) (hne : x ≠ [])
      (upper : ∀ ch ∈ x, 'A' ≤ ch ∧ ch ≤ 'Z') {a b c d e : Nat}
      (ha : a = i + w) (hb : b = a + 4 + (u+1)) (hc : c = b + x.length + v)
      (hd : d = c + 1 + y) (he : e = d + 3 + z) :
      Source (e+1) cs ts fs →
      Source i (spaces w ++ "type".toList ++ spaces (u+1) ++ x ++ spaces v ++ ['='] ++
        spaces y ++ "i32".toList ++ spaces z ++ ';' :: cs)
        (⟨.type_, ⟨a,a+4⟩⟩ :: ⟨.ident (String.ofList x), ⟨b,b+x.length⟩⟩ ::
         ⟨.equal, ⟨c,c+1⟩⟩ :: ⟨.ident "i32", ⟨d,d+3⟩⟩ :: ⟨.semi, ⟨e,e+1⟩⟩ :: ts)
        (field (String.ofList x) ⟨b,b+x.length⟩ ⟨a,e+1⟩ :: fs)

/-- Expected winner of longest-match competition at a terminal. Only these five
kinds occur in `Source`. -/
def rule : Token → Lex.Rule
  | .type_ => .fixed "type" .type_
  | .equal => .fixed "=" .equal
  | .semi => .fixed ";" .semi
  | .ident _ => .ident
  | .eof => .eof
  | _ => .any

/-- Remaining lexical obligation, separate from the grammar: check only rule choice
and width on the original characters, never `Lex.step`, `lex`, or parser results. -/
def Winners (cs : Array Char) (i : Nat) : List LToken → Prop
  | [] => True
  | t :: ts =>
    (i < t.loc.start → Lex.best cs i = some (.white, t.loc.start - i)) ∧
    Lex.best cs t.loc.start = some (rule t.tok, t.loc.stop - t.loc.start) ∧
    Winners cs t.loc.stop ts

end Silmaril.Wasm.Wax.Full.Parse.Alias
