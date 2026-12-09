module

import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs

/-! # `(@string …)` and `(@char …)`: the text-only notation, on constructed target IR

**These tests construct the target IR by hand.** The production lowering does not emit
`Instr.sugar` yet; it emits the expansion alone (the interface is under coordination). For
five corpus cases (`tests/wax-full/cases/strings/{default_type,expected_type,
wide_from_bytes,global_string,chars}.wax`), the module below wraps the instructions the
lowering emits today in `Instr.sugar () form expansion`. The checks are:
- **Wax WAT** now prints the notation, `(@string $t? "…")` and `(@char "c")`, exactly as
  `wax -f wat --unfold` (comment and blank lines dropped);
- **plain WAT is unchanged**: `--desugar` output, which is the expansion;
- **binary is unchanged**: the reference's bytes.

Source trivia (comments) is a separate matter: the IR carries none, so this file's
expectations, like the corpus comparisons, drop comment lines. `tests/wax-full/text/modules.py`
(item 13) ties every expectation to `wax` v0.3.0. -/

namespace Silmaril.Wasm.Wax.Full.Wat.SugarTests

meta section

open Target Target.Text

def defaultTypeWax : String := r#"(func $hello (export "hello") (result i32)
  (local $s (ref $<string>))
  (@string "hello")
  local.set $s
  local.get $s
  i32.const 0
  (@char "H")
  array.set $<string>
  local.get $s
  array.len
)
(type $<string> (array (mut i8)))
"#

def defaultTypePlain : String := r#"(func $hello (export "hello") (result i32)
  (local $s (ref $<string>))
  i32.const 104
  i32.const 101
  i32.const 108
  i32.const 108
  i32.const 111
  array.new_fixed $<string> 5
  local.set $s
  local.get $s
  i32.const 0
  i32.const 72
  array.set $<string>
  local.get $s
  array.len
)
(type $<string> (array (mut i8)))
"#

def defaultTypeHex : String := r#"0061736d010000000108025e78016000017f030201010709010568656c6c6f00000a2a01280101640041e80041e50041ec0041ec0041ef00fb08000521002000410041c800fb0e002000fb0f0b0024046e616d65010801000568656c6c6f0206010001000173040b0100083c737472696e673e"#

def expectedTypeWax : String := r#"(type $chars (array i8))
(type $wide (array (mut i16)))
(func $len (param $w (ref $wide)) (result i32)
  local.get $w
  array.len
)
(func $f (export "f") (result (ref $chars))
  (local $s (ref $chars))
  (@string $chars "yo")
  local.set $s
  (@string $wide "abc")
  call $len
  drop
  local.get $s
)
"#

def expectedTypePlain : String := r#"(type $chars (array i8))
(type $wide (array (mut i16)))
(func $len (param $w (ref $wide)) (result i32)
  local.get $w
  array.len
)
(func $f (export "f") (result (ref $chars))
  (local $s (ref $chars))
  i32.const 121
  i32.const 111
  array.new_fixed $chars 2
  local.set $s
  i32.const 97
  i32.const 98
  i32.const 99
  array.new_fixed $wide 3
  call $len
  drop
  local.get $s
)
"#

def expectedTypeHex : String := r#"0061736d010000000112045e78005e770160016401017f60000164000303020203070501016600010a2c0206002000fb0f0b230101640041f90041ef00fb080002210041e10041e20041e300fb08010310001a20000b002d046e616d6501090200036c656e010166020b0200010001770101000173040e0200056368617273010477696465"#

def wideFromBytesWax : String := r#"(type $wide (array i16))
(func $w (export "w") (result (ref $wide))
  (@string $wide "été")
)
"#

def wideFromBytesPlain : String := r#"(type $wide (array i16))
(func $w (export "w") (result (ref $wide))
  i32.const 233
  i32.const 116
  i32.const 233
  array.new_fixed $wide 3
)
"#

def wideFromBytesHex : String := r#"0061736d010000000109025e7700600001640003020101070501017700000a11010f0041e90141f40041e901fb0800030b0014046e616d65010401000177040701000477696465"#

def globalStringWax : String := r#"(type $chars (array i8))
(global $greeting (ref $chars)
  (@string $chars "hi!")
)
(func $greeting_len (export "greeting_len") (result i32)
  global.get $greeting
  array.len
)
"#

def globalStringPlain : String := r#"(type $chars (array i8))
(global $greeting (ref $chars)
  i32.const 104
  i32.const 105
  i32.const 33
  array.new_fixed $chars 3
)
(func $greeting_len (export "greeting_len") (result i32)
  global.get $greeting
  array.len
)
"#

def globalStringHex : String := r#"0061736d010000000108025e78006000017f0302010106110164000041e80041e9004121fb0800030b0710010c6772656574696e675f6c656e00000a080106002300fb0f0b002d046e616d65010f01000c6772656574696e675f6c656e04080100056368617273070b0100086772656574696e67"#

def charsWax : String := r#"(func $sum (export "sum") (result i32)
  (@char "A")
  (@char "\n")
  i32.add
  (@char "A")
  i32.add
  (@char "😀")
  i32.add
  (@char "é")
  i32.add
  (@char "'")
  i32.add
)
"#

def charsPlain : String := r#"(func $sum (export "sum") (result i32)
  i32.const 65
  i32.const 10
  i32.add
  i32.const 65
  i32.add
  i32.const 128512
  i32.add
  i32.const 233
  i32.add
  i32.const 39
  i32.add
)
"#

def charsHex : String := r#"0061736d010000000105016000017f030201000707010373756d00000a1a01180041c100410a6a41c1006a4180ec076a41e9016a41276a0b000d046e616d65010601000373756d"#

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

def renderM (mode : Mode) (m : Target.Text.Module) : String :=
  match renderModule mode m with
  | .ok s => s
  | .error e => "error: " ++ e

def bytesM (m : Target.Text.Module) : String :=
  match Resolve.module_ {} m >>= Binary.outputBytes with
  | .ok b => hex b.toList
  | .error e => "error: " ++ e

def v (s : String) : TIdx := .id s
def i32c (n : Nat) : TInstr := .const (.i32 (toString n))
def sig (ps : List (String × TValType)) (rs : List TValType) : TFuncType :=
  ⟨(ps.map fun (n, t) => (some n, t)).toArray, rs.toArray⟩
def ref (h : String) : TValType := .ref ⟨false, .type (v h)⟩
def fn (id : String) (ps : List (String × TValType)) (rs : List TValType) (body : List TInstr)
    (locals : List (Option String × TValType) := []) (ex : List String := []) : ModuleField :=
  .func (some id) (none, some (sig ps rs)) locals body ex none
def arrT (id : String) (isMut : Bool) (p : PackedType) : ModuleField :=
  .types #[(some id, ⟨.array ⟨isMut, .packed p⟩, none, true, none, none⟩)]

/-- `(@string $t? "text")` over the array type `arr`, with its expansion: one
`i32.const` per element (bytes, or UTF-16 code units for an `i16` array), then
`array.new_fixed`. -/
def str (printed : Option String) (arr : String) (text : String) (wide := false) : TInstr :=
  let units := if wide then text.toList.map Char.toNat else text.toUTF8.toList.map (·.toNat)
  .sugar () (.string (printed.map v) [text.toUTF8.toList])
    (units.map i32c ++ [.arrayNewFixed (v arr) units.length])

def chr (c : Char) : TInstr := .sugar () (.char c) [i32c c.toNat]

def defaultType : Target.Text.Module where
  fields := [fn "hello" [] [.i32]
    [str none "<string>" "hello", .localSet (v "s"), .localGet (v "s"), i32c 0, chr 'H',
     .arraySet (v "<string>"), .localGet (v "s"), .arrayLen]
    [(some "s", ref "<string>")] ["hello"],
    arrT "<string>" true .i8]

def expectedType : Target.Text.Module where
  fields := [arrT "chars" false .i8, arrT "wide" true .i16,
    fn "len" [("w", ref "wide")] [.i32] [.localGet (v "w"), .arrayLen],
    fn "f" [] [ref "chars"]
      [str (some "chars") "chars" "yo", .localSet (v "s"), str (some "wide") "wide" "abc" true,
       .call (v "len"), .drop, .localGet (v "s")]
      [(some "s", ref "chars")] ["f"]]

def wideFromBytes : Target.Text.Module where
  fields := [arrT "wide" false .i16,
    fn "w" [] [ref "wide"] [str (some "wide") "wide" "été" true] [] ["w"]]

def globalString : Target.Text.Module where
  fields := [arrT "chars" false .i8,
    .global (some "greeting") ⟨false, ref "chars"⟩ [str (some "chars") "chars" "hi!"] [],
    fn "greeting_len" [] [.i32] [.globalGet (v "greeting"), .arrayLen] [] ["greeting_len"]]

def chars : Target.Text.Module where
  fields := [fn "sum" [] [.i32]
    [chr 'A', chr '\n', .binOp (.i32 .add), chr 'A', .binOp (.i32 .add), chr '😀',
     .binOp (.i32 .add), chr 'é', .binOp (.i32 .add), chr '\'', .binOp (.i32 .add)]
    [] ["sum"]]

#guard renderM .wax defaultType == defaultTypeWax
#guard renderM .plain defaultType == defaultTypePlain
#guard bytesM defaultType == defaultTypeHex
#guard renderM .wax expectedType == expectedTypeWax
#guard renderM .plain expectedType == expectedTypePlain
#guard bytesM expectedType == expectedTypeHex
#guard renderM .wax wideFromBytes == wideFromBytesWax
#guard renderM .plain wideFromBytes == wideFromBytesPlain
#guard bytesM wideFromBytes == wideFromBytesHex
#guard renderM .wax globalString == globalStringWax
#guard renderM .plain globalString == globalStringPlain
#guard bytesM globalString == globalStringHex
#guard renderM .wax chars == charsWax
#guard renderM .plain chars == charsPlain
#guard bytesM chars == charsHex

/-! Plain WAT and binary are exactly those of the expansion alone (the module the lowering
produces today), so wrapping the expansion in `sugar` changes Wax WAT only. -/

def expanded (m : Target.Text.Module) : Target.Text.Module := SugarExpand.expand m

#guard [defaultType, expectedType, wideFromBytes, globalString, chars].all fun m =>
  renderM .plain m == renderM .plain (expanded m) && bytesM m == bytesM (expanded m) &&
  renderM .wax m != renderM .wax (expanded m)

/-! ## The shape invariant (`SugarExpand.check`)

Every output — Wax WAT, plain WAT and binary — accepts a notation only when its expansion
has the accepted shape. Each malformed node below is refused by all three, so no output
can disagree with another about what the node means. -/

def refused (m : Target.Text.Module) : Bool :=
  (renderM .wax m).startsWith "error: " && (renderM .plain m).startsWith "error: " &&
  (bytesM m).startsWith "error: "

def body (is : List TInstr) : Target.Text.Module where
  fields := [arrT "s" false .i8, fn "f" [] [ref "s"] is [] ["f"], fn "g" [] [] [] [] []]

def strNode (e : List TInstr) (ty : Option String := some "s") : TInstr :=
  .sugar () (.string (ty.map v) ["hi".toUTF8.toList]) e

-- The well-formed node is accepted everywhere.
#guard !refused (body [strNode [i32c 104, i32c 105, .arrayNewFixed (v "s") 2]])
-- A string: wrong count, wrong bytes, wrong type, non-decimal literal, an extra or a
-- foreign instruction (a call, `ref.func`, a conditional) in the expansion.
#guard refused (body [strNode [i32c 104, i32c 105, .arrayNewFixed (v "s") 3]])
#guard refused (body [strNode [i32c 104, i32c 106, .arrayNewFixed (v "s") 2]])
#guard refused (body [strNode [i32c 104, i32c 105, .arrayNewFixed (v "t") 2]])
#guard refused (body [strNode [.const (.i32 "0x68"), i32c 105, .arrayNewFixed (v "s") 2]])
#guard refused (body [strNode [i32c 104, i32c 105, .arrayNewFixed (v "s") 2, .drop]])
#guard refused (body [strNode [.call (v "g"), i32c 104, i32c 105, .arrayNewFixed (v "s") 2]])
#guard refused (body [strNode [.refFunc (v "g"), .drop, i32c 104, i32c 105,
  .arrayNewFixed (v "s") 2]])
#guard refused (body [strNode [.ifAnnotation (.var "gc") [i32c 104] none, i32c 105,
  .arrayNewFixed (v "s") 2]])
-- A character: exactly one decimal `i32.const` of its code point.
#guard refused (body [.sugar () (.char 'A') [i32c 66], .drop, strNode [i32c 104, i32c 105,
  .arrayNewFixed (v "s") 2]])
#guard refused (body [.sugar () (.char 'A') [i32c 65, i32c 65], .drop, .drop,
  strNode [i32c 104, i32c 105, .arrayNewFixed (v "s") 2]])
-- Nested anywhere: inside a block, a conditional annotation's branch, a global initializer.
#guard refused (body [.block none none [.sugar () (.char 'A') [i32c 66], .drop],
  strNode [i32c 104, i32c 105, .arrayNewFixed (v "s") 2]])
#guard refused { fields := [arrT "s" false .i8,
  .global (some "x") ⟨false, ref "s"⟩ [strNode [i32c 104, .arrayNewFixed (v "s") 1]] []] }

/-! Hints. On a character the hint stays on its one instruction, in plain WAT and in the
binary alike. On a string, whose expansion has several instructions, it is refused. -/

def freq : Hints TIdx := { freq := some 7 }

def hintedChar (i : TInstr) : Target.Text.Module where
  fields := [fn "f" [] [.i32] [.hinted freq i] [] ["f"]]

#guard renderM .plain (hintedChar (chr 'A')) == renderM .plain (hintedChar (i32c 65))
#guard bytesM (hintedChar (chr 'A')) == bytesM (hintedChar (i32c 65))
#guard !(bytesM (hintedChar (chr 'A'))).startsWith "error: "
#guard refused (body [.hinted freq (strNode [i32c 104, i32c 105, .arrayNewFixed (v "s") 2])])

/-! The resolver never meets a notation: it is expanded over the whole module first,
before declaration discovery, in plain WAT and binary alike. A body resolved directly
(without `Resolve.module_`) refuses one. -/

#guard match Resolve.resolveBody {} (Resolve.TypeUses.ofTypes 0 []) [chr 'A'] with
  | .error _ => true
  | .ok _ => false

end

end Silmaril.Wasm.Wax.Full.Wat.SugarTests
