module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Bytes.Defs
public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Quoted

inductive ByteEscapes : List Char → Except EscapeError (List UInt8 × List Char) → Prop where
  | truncated : ByteEscapes [] (.error .truncated)
  | octal {c rest seed digits} : tag c = .octal seed → OctalRuns 2 rest digits →
      octalValue seed digits ≤ 255 →
      ByteEscapes (c :: rest) (.ok ([(octalValue seed digits).toUInt8], rest.drop digits.length))
  | largeOctal {c rest seed digits} : tag c = .octal seed → OctalRuns 2 rest digits →
      255 < octalValue seed digits → ByteEscapes (c :: rest) (.error (.octalByteRange (octalValue seed digits)))
  | shortHex {c rest} : tag c = .fixed .hex → short 2 rest = true → ByteEscapes (c :: rest) (.error (.shortDigits .hex))
  | invalidHex {c rest} : tag c = .fixed .hex → short 2 rest = false → hexValue (rest.take 2) = none →
      ByteEscapes (c :: rest) (.error (.invalidDigits .hex))
  | hex {c rest value} : tag c = .fixed .hex → short 2 rest = false → hexValue (rest.take 2) = some value →
      ByteEscapes (c :: rest) (.ok ([value.toUInt8], rest.drop 2))
  | text {c rest decoded suffix} : (∀ d, tag c ≠ .octal d) → tag c ≠ .fixed .hex →
      Escapes (c :: rest) (.ok (decoded, suffix)) → ByteEscapes (c :: rest) (.ok (utf8Piece decoded, suffix))
  | textFault {c rest error} : (∀ d, tag c ≠ .octal d) → tag c ≠ .fixed .hex →
      Escapes (c :: rest) (.error error) → ByteEscapes (c :: rest) (.error error)

inductive ByteBodies : List Char → Except EscapeError (List UInt8) → Prop where
  | done : ByteBodies [] (.ok [])
  | scalar {c rest out} : c ≠ '\\' → ByteBodies rest out →
      ByteBodies (c :: rest) (out.map (String.utf8EncodeChar c ++ ·))
  | fault {input error} : ByteEscapes input (.error error) → ByteBodies ('\\' :: input) (.error error)
  | escaped {input piece rest out} : ByteEscapes input (.ok (piece, rest)) → ByteBodies rest out →
      ByteBodies ('\\' :: input) (out.map (piece ++ ·))

inductive DecodesBytes : Bool → List Char → Except EscapeError (Array UInt8) → Prop where
  | raw {body} : DecodesBytes true body (.ok (body.flatMap String.utf8EncodeChar).toArray)
  | cooked {body out} : ByteBodies body out → DecodesBytes false body (out.map List.toArray)

end Silmaril.Languages.Starlark.Frontend.Quoted
