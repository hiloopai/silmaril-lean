module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Quoted

/-- The maximal initial octal run, stopping also at the digit budget. -/
inductive OctalRuns : Nat → List Char → List Char → Prop where
  | cap {input} : OctalRuns 0 input []
  | empty {cap} : OctalRuns (cap + 1) [] []
  | stop {cap c rest} : isOctal c = false → OctalRuns (cap + 1) (c :: rest) []
  | digit {cap c rest digits} : isOctal c = true → OctalRuns cap rest digits → OctalRuns (cap + 1) (c :: rest) (c :: digits)

inductive Escapes : List Char → Except EscapeError (Option Char × List Char) → Prop where
  | truncated : Escapes [] (.error .truncated)
  | continuation {c rest} : tag c = .continuation → Escapes (c :: rest) (.ok (none, rest))
  | simple {c rest decoded} : tag c = .simple decoded → Escapes (c :: rest) (.ok (some decoded, rest))
  | unknown {c rest} : tag c = .unknown → Escapes (c :: rest) (.error (.unknown c))
  | octal {c rest seed digits} : tag c = .octal seed → OctalRuns 2 rest digits →
      Escapes (c :: rest) ((octalScalar (octalValue seed digits)).map (fun ch => (some ch, rest.drop digits.length)))
  | short {c form rest} : tag c = .fixed form → short form.width rest = true → Escapes (c :: rest) (.error (.shortDigits form))
  | invalid {c form rest} : tag c = .fixed form → short form.width rest = false → hexValue (rest.take form.width) = none →
      Escapes (c :: rest) (.error (.invalidDigits form))
  | fixed {c form rest value} : tag c = .fixed form → short form.width rest = false → hexValue (rest.take form.width) = some value →
      Escapes (c :: rest) ((fixedScalar form value).map (fun ch => (some ch, rest.drop form.width)))

/-- A body derivation records only reached steps. A bad escape has no tail
premise; output before a failure is never emitted as a token. -/
inductive Cooked : List Char → Except EscapeError (List Char) → Prop where
  | done : Cooked [] (.ok [])
  | plain {c rest out} : c ≠ '\\' → Cooked rest out → Cooked (c :: rest) (out.map (c :: ·))
  | failed {rest error} : Escapes rest (.error error) → Cooked ('\\' :: rest) (.error error)
  | continued {input rest out} : Escapes input (.ok (none, rest)) → Cooked rest out → Cooked ('\\' :: input) out
  | emitted {input rest out c} : Escapes input (.ok (some c, rest)) → Cooked rest out → Cooked ('\\' :: input) (out.map (c :: ·))

inductive Decodes : Bool → List Char → Except EscapeError String → Prop where
  | raw {body} : Decodes true body (.ok (String.ofList body))
  | cooked {body out} : Cooked body out → Decodes false body (out.map String.ofList)

end Silmaril.Languages.Starlark.Frontend.Quoted
