module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Frontend.Quoted

def utf8Piece (decoded : Option Char) : List UInt8 :=
  decoded.elim [] String.utf8EncodeChar

/-- In a bytes literal, numeric octal and `x` escapes emit one byte, not
UTF-8 for the corresponding scalar. Unicode escapes retain UTF-8 encoding. -/
def byteEscape : List Char → Except EscapeError (List UInt8 × List Char)
  | [] => .error .truncated
  | c :: rest =>
    match tag c with
    | .octal seed =>
      let digits := takeOctal 2 rest
      let n := octalValue seed digits
      if 255 < n then .error (.octalByteRange n)
      else .ok ([n.toUInt8], rest.drop digits.length)
    | .fixed .hex =>
      if short 2 rest then .error (.shortDigits .hex)
      else match hexValue (rest.take 2) with
      | none => .error (.invalidDigits .hex)
      | some n => .ok ([n.toUInt8], rest.drop 2)
    | _ => (escape (c :: rest)).map fun (decoded, tail) => (utf8Piece decoded, tail)

/-- Body input has already been delimited and had physical CR/CRLF
normalized. No output UTF-8 validation or canonicalization is performed. -/
def decodeBytes (raw : Bool) (body : List Char) : Except EscapeError (Array UInt8) :=
  if raw then .ok (body.flatMap String.utf8EncodeChar).toArray
  else (go (body.length + 1) body []).map List.toArray
where
  go : Nat → List Char → List UInt8 → Except EscapeError (List UInt8)
    | _, [], acc => .ok acc.reverse
    | 0, _ :: _, _ => .error .exhausted
    | fuel + 1, c :: tail, acc =>
      if c = '\\' then do
        let (decoded, rest) ← byteEscape tail
        go fuel rest (decoded.reverse ++ acc)
      else go fuel tail ((String.utf8EncodeChar c).reverse ++ acc)

end Silmaril.Languages.Starlark.Frontend.Quoted
