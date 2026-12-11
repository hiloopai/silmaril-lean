module

public import Silmaril.Wasm.Wax.Full.Parse.Alias.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias.Complete

/-! # Source completeness for restricted Full Wax i32 aliases

`Source` specifies the following grammar, with `S` a single U+0020 space:

```
M ::= S* EOF | S* ';' M | S* 'type' S+ [A-Z]+ S* '=' S* 'i32' S* ';' M
```

All characters are ASCII. Byte input is exactly the list of their character
codes, one byte per character. Locations are zero-based half-open byte spans:
the identifier covers the name alone and the field runs from `type` through
its required `;`. EOF is zero-width after trailing spaces. Extra semicolons
produce no fields. Names need not be distinct; order and locations are preserved.

`Source` has no lexer or parser premises. These are sufficient conditions for
production success, not a converse or a claim about elaboration. No caller fuel.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Parse.Alias.Complete

variable {cs : List Char} {ts : List LToken} {fs : Module Loc}

/-- Selection on the original array, starting at any in-bounds suffix cursor. -/
theorem winners {arr : Array Char} {i : Nat} (g : Source i cs ts fs) (hi : i ≤ arr.size)
    (h : arr.toList.drop i = cs) : Winners arr i ts :=
  Proofs.Wasm.Wax.Full.Parse.Alias.Complete.winners g hi h

theorem lex_eq {b : ByteArray} (g : Source 0 cs ts fs)
    (hb : b.data.toList = cs.map (fun c => c.toNat.toUInt8)) : lex b = .ok ts.toArray :=
  lex_of_winners g hb (winners g (by simp) (by simp))

theorem parseString_eq {s : String} (g : Source 0 s.toList ts fs) : parseString s = .ok fs :=
  parseString_of_winners g (winners g (by simp) (by simp))

theorem parseBytes_eq {b : ByteArray} (g : Source 0 cs ts fs)
    (hb : b.data.toList = cs.map (fun c => c.toNat.toUInt8)) : parseBytes b = .ok fs :=
  parseBytes_of_winners g hb (winners g (by simp) (by simp))

end Silmaril.Wasm.Wax.Full.Parse.Alias.Complete
