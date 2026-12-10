module

meta import Silmaril.Calculi.Forth.Languages.Maps
meta import Silmaril.Calculi.Forth.Concrete.Defs

/-! # Executable translations between word languages -/

namespace Silmaril.Calculi.Forth

private meta abbrev strings : Alphabet := ⟨String, String, StackOp⟩

-- Symbol "copy" has a native dictionary entry. The literal "copy" remains data.
private meta abbrev named : NamedLanguage where
  sig := strings
  table
    | "copy" => some (.primitive .dup)
    | "twice" => some (.body [.inr "copy", .inr "copy"])
    | _ => none
  prim := StackOp.apply
  test := (· != "")

#guard (named.run 10 [.inl "copy", .inr "twice"] []).bind Except.toOption =
  some ["copy", "copy", "copy"]

-- Two distinct token numbers decode to the same operation. The entry and
-- its definition are both written in the raw language.
private meta def decode : Nat → strings.Word
  | 0 => .call "copy"
  | 1 | 2 => .prim .dup
  | 3 => .call "missing"
  | _ => .lit "copy"

private meta def raw : RawLanguage :=
  .ofDictionary strings Nat decode (fun x => if x == "copy" then some [1] else none)
    StackOp.apply (· != "")

private meta def direct (n : Nat) (ws : List Nat) (s : List String) : Option (Outcome String) :=
  raw.run n ws s

private meta def hidden (n : Nat) (ws : List Nat) (s : List String := []) : Option (Outcome String) :=
  (RawLanguage.hide.obj raw).run n (Presentation.nameCode (raw.lower ws)) s

#guard (direct 5 [7, 0] []).bind Except.toOption = some ["copy", "copy"]
#guard (hidden 7 [7, 0]).bind Except.toOption = some ["copy", "copy"]
#guard (hidden 5 [7, 2]).bind Except.toOption = some ["copy", "copy"]

-- Hiding a successful primitive introduces a dispatch and a return.
#guard (direct 2 [1] ["x"]).bind Except.toOption = some ["x", "x"]
#guard (hidden 2 [1] ["x"]).isNone
#guard (hidden 4 [1] ["x"]).bind Except.toOption = some ["x", "x"]

#guard match hidden 2 [2] with
  | some (.error .underflow) => true
  | _ => false

#guard match hidden 1 [3] with
  | some (.error .unknown) => true
  | _ => false

-- A recursive definition with a branch exercises both kinds of saved frames.
private meta def factorial : Bool :=
  match Concrete.parse ": fact dup 0= if drop 1 else dup 1 - recurse * then ; 5 fact" with
  | .error _ => false
  | .ok p =>
    let X : Presentation := ⟨⟨Int, Nat, Concrete.Prim⟩, p.machine⟩
    let ws := Presentation.nameCode (X := X.sig) p.main
    let out : Option (Outcome Int) := (Presentation.hide.obj X).run 384 ws []
    out.bind Except.toOption == some [120]

#guard factorial

end Silmaril.Calculi.Forth
