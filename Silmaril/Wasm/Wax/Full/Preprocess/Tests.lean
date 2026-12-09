module

import Silmaril.Wasm.Wax.Full.Preprocess.Defs
meta import Silmaril.Wasm.Wax.Full.Preprocess.Defs

/-! # Tests for Wax conditional specialization

Checks of `parseDefine`, `evalCond` and `specialize` on hand-built trees (the parser is a
separate module). The module-level cases mirror runs of the reference compiler `wax` 0.3.0 with
`-D` on the same source, recorded in the comments.
-/

namespace Silmaril.Wasm.Wax.Full.PreprocessTests

open Silmaril.Wasm.Wax.Full

/-- Equality of results, for the checks below. -/
private instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

/-- The UTF-8 bytes of a string. -/
def B (s : String) : List UInt8 := s.toUTF8.toList

/-- A located value at a dummy location. -/
def L {α : Type} (x : α) : Located α := ⟨x, ⟨0, 0⟩⟩

/-- An unhinted instruction at a dummy location. -/
def I (d : InstrDesc Loc) : Instr Loc := .ofDesc d ⟨0, 0⟩

/-- A condition variable. -/
def v (x : String) : Cond := .var (L x)

/-- `evalCond`, with errors flattened to `none`. -/
def ev (env : List (String × CondValue)) (c : Cond) : Option CondResult :=
  (evalCond env c).toOption

/-- Whether `evalCond` reports an error. -/
def evErr (env : List (String × CondValue)) (c : Cond) : Bool :=
  match evalCond env c with
  | .error _ => true
  | .ok _ => false

/-! ## `parseDefine` and OCaml integers -/

#guard parseDefine "debug" == .ok ("debug", .bool true)
#guard parseDefine "debug=true" == .ok ("debug", .bool true)
#guard parseDefine "debug=false" == .ok ("debug", .bool false)
#guard parseDefine "v=1.2.3" == .ok ("v", .version 1 2 3)
#guard parseDefine "v=0x10.0b1.1_000" == .ok ("v", .version 16 1 1000)
#guard parseDefine "v=1.2" == .ok ("v", .string (B "1.2"))
#guard parseDefine "v=1.-2.3" == .ok ("v", .string (B "1.-2.3"))
#guard parseDefine "v=1.2.3.4" == .ok ("v", .string (B "1.2.3.4"))
#guard parseDefine "os=linux=x" == .ok ("os", .string (B "linux=x"))
#guard parseDefine "os=" == .ok ("os", .string (B ""))
#guard (parseDefine "=1" matches .error _)
#guard (parseDefine "1x=1" matches .error _)
#guard (parseDefine "_" matches .error _)
#guard parseDefine "_a'b" == .ok ("_a'b", .bool true)
#guard parseDefine "é" == .ok ("é", .bool true)

#guard ocamlIntOfString? "42" == some 42
#guard ocamlIntOfString? "-42" == some (-42)
#guard ocamlIntOfString? "+0o17" == some 15
#guard ocamlIntOfString? "1__2" == some 12
#guard ocamlIntOfString? "_1" == none
#guard ocamlIntOfString? "0x" == none
#guard ocamlIntOfString? "" == none
#guard ocamlIntOfString? "4611686018427387903" == some 4611686018427387903
#guard ocamlIntOfString? "4611686018427387904" == none
#guard ocamlIntOfString? "-4611686018427387904" == some (-4611686018427387904)
-- Unsigned representations wrap modulo 2^63.
#guard ocamlIntOfString? "0x4000000000000000" == some (-4611686018427387904)
#guard ocamlIntOfString? "0x8000000000000000" == none
#guard ocamlIntOfString? "-0x4000000000000001" == some 4611686018427387903

/-! ## Partial evaluation -/

#guard ev [("d", .bool true)] (v "d") == some .true_
#guard ev [("d", .bool true), ("d", .bool false)] (v "d") == some .false_
#guard ev [] (v "d") == some (.residual (v "d"))
#guard evErr [("d", .string (B "s"))] (v "d")
#guard evErr [("d", .version 1 0 0)] (v "d")

-- all/any/not, with the residual simplified to the unknown part.
#guard ev [("a", .bool true)] (.and [v "a", v "b"]) == some (.residual (v "b"))
#guard ev [("a", .bool false)] (.and [v "a", v "b"]) == some .false_
#guard ev [] (.and []) == some .true_
#guard ev [] (.or []) == some .false_
#guard ev [("a", .bool false)] (.or [v "a", v "b", v "c"]) ==
  some (.residual (.or [v "b", v "c"]))
#guard ev [("a", .bool true)] (.or [v "b", v "a"]) == some .true_
#guard ev [] (.not (v "b")) == some (.residual (.not (v "b")))
#guard ev [("b", .bool false)] (.not (v "b")) == some .true_

-- Versions.
#guard ev [("v", .version 1 2 3)] (.cmp .ge (v "v") (.version 1 2 3)) == some .true_
#guard ev [("v", .version 1 2 3)] (.cmp .lt (v "v") (.version 1 10 0)) == some .true_
#guard ev [("v", .version 2 0 0)] (.cmp .le (v "v") (.version 1 99 99)) == some .false_
#guard ev [("v", .version 1 2 3)] (.cmp .gt (.version 1 2 4) (v "v")) == some .true_
#guard ev [] (.cmp .eq (.version 1 2 3) (.version 1 2 3)) == some .true_
#guard ev [] (.cmp .ge (v "v") (.version 1 0 0)) ==
  some (.residual (.cmp .ge (v "v") (.version 1 0 0)))
#guard evErr [("v", .bool true)] (.cmp .ge (v "v") (.version 1 0 0))

-- Strings: equality folds, ordering stays residual.
#guard ev [("os", .string (B "linux"))] (.cmp .eq (v "os") (.string (L "linux".toUTF8.toList))) == some .true_
#guard ev [("os", .string (B "mac"))] (.cmp .ne (.string (L "linux".toUTF8.toList)) (v "os")) == some .true_
#guard ev [("os", .string (B "mac"))] (.cmp .lt (v "os") (.string (L "z".toUTF8.toList))) ==
  some (.residual (.cmp .lt (v "os") (.string (L "z".toUTF8.toList))))
#guard ev [] (.cmp .lt (.string (L "a".toUTF8.toList)) (.string (L "b".toUTF8.toList))) ==
  some (.residual (.cmp .lt (.string (L "a".toUTF8.toList)) (.string (L "b".toUTF8.toList))))
#guard evErr [("os", .version 1 0 0)] (.cmp .eq (v "os") (.string (L "linux".toUTF8.toList)))

-- `=`/`!=` between boolean sub-conditions (`combine_bool`).
#guard ev [("a", .bool true)] (.cmp .eq (v "a") (v "b")) == some (.residual (v "b"))
#guard ev [("a", .bool true)] (.cmp .ne (v "a") (v "b")) == some (.residual (.not (v "b")))
#guard ev [("a", .bool false), ("b", .bool false)] (.cmp .eq (v "a") (v "b")) == some .true_
#guard ev [] (.cmp .eq (v "a") (v "b")) == some (.residual (.cmp .eq (v "a") (v "b")))
#guard ev [("a", .bool true)] (.cmp .lt (v "a") (v "b")) ==
  some (.residual (.cmp .lt (v "a") (v "b")))
#guard ev [] (.cmp .eq (v "a") (.version 1 0 0)) ==
  some (.residual (.cmp .eq (v "a") (.version 1 0 0)))
#guard ev [] (.cmp .eq (.string (L "s".toUTF8.toList)) (.version 1 0 0)) ==
  some (.residual (.cmp .eq (.string (L "s".toUTF8.toList)) (.version 1 0 0)))

/-! ## Splicing

The module below is

```
#[if(debug)] { fn dbg() {} } #[else] { fn nodbg() {} }
#[export = "g", if(not(portable))]
fn g() {
  #[if(all(debug, version >= (1, 2, 3)))] { nop; }
  #[if(any(os = "linux", x))] { unreachable; } #[else] { nop; }
}
```
-/

/-- `fn name() { body }` with attributes. -/
def fn (name : String) (body : List (Instr Loc)) (attrs : List Attribute := []) :
    Located (ModuleField Loc) :=
  L (.func (L name) none (some ⟨[], []⟩) (none, body) attrs)

/-- `#[export = "g", if(c)]`. -/
def exportIf (c : Option Cond) : Attribute :=
  { name := "export", value := some (I (.string none "g".toUTF8.toList)),
    guard := c.map L, span := ⟨0, 0⟩ }

/-- A statement-level conditional. -/
def ifAnn (c : Cond) (t : List (Instr Loc)) (e : Option (List (Instr Loc))) : Instr Loc :=
  I (.ifAnnotation c (L t) (e.map L))

def verGe : Cond := .cmp .ge (v "version") (.version 1 2 3)
def osLinux : Cond := .cmp .eq (v "os") (.string (L "linux".toUTF8.toList))

def sample : Module Loc :=
  [ L (.conditional (v "debug") (L [fn "dbg" []]) (some (L [fn "nodbg" []]))),
    fn "g" [ ifAnn (.and [v "debug", verGe]) [I .nop] none,
             ifAnn (.or [osLinux, v "x"]) [I .unreachable] (some [I .nop]) ]
      [exportIf (some (.not (v "portable")))] ]

/- `wax a.wax -f wax -D debug -D version=1.2.3 -D os=linux` prints
`fn dbg() {}`, then `g` with its guarded export kept and body `nop; unreachable;`. -/
#guard specialize [("debug", .bool true), ("version", .version 1 2 3), ("os", .string (B "linux"))]
    sample ==
  .ok [fn "dbg" [], fn "g" [I .nop, I .unreachable] [exportIf (some (.not (v "portable")))]]

/- `wax a.wax -f wax -D debug=false -D portable -D x=false -D os=mac` prints `fn nodbg() {}` and
`fn g() { nop; }`: the false guard drops the export attribute. -/
#guard specialize [("debug", .bool false), ("portable", .bool true), ("x", .bool false),
    ("os", .string (B "mac"))] sample ==
  .ok [fn "nodbg" [], fn "g" [I .nop] []]

/- `wax a.wax -f wax -D x` keeps the field conditional and the first statement conditional
(simplified: nothing is known about them) and splices `unreachable;`. -/
#guard specialize [("x", .bool true)] sample ==
  .ok [ L (.conditional (v "debug") (L [fn "dbg" []]) (some (L [fn "nodbg" []]))),
        fn "g" [ifAnn (.and [v "debug", verGe]) [I .nop] none, I .unreachable]
          [exportIf (some (.not (v "portable")))] ]

/- `wax a.wax -f wax -D debug=s` fails: "Variable $debug is set to a non-boolean value but
used as a boolean here." -/
#guard (specialize [("debug", .string (B "s"))] sample matches .error _)

/- A true guard is removed, keeping the attribute. -/
#guard specialize [("portable", .bool false)] [fn "g" [] [exportIf (some (.not (v "portable")))]] ==
  .ok [fn "g" [] [exportIf none]]

/- No bindings: the identity, even on a tree the walk would reject. -/
#guard specialize [] [L (.global (L "c") false none (ifAnn (v "d") [] none) [])] ==
  .ok [L (.global (L "c") false none (ifAnn (v "d") [] none) [])]

/- A conditional in an expression position is an internal error. -/
#guard (specialize [("d", .bool true)] [L (.global (L "c") false none (ifAnn (v "d") [] none) [])]
  matches .error _)

/- A false field conditional without `#[else]` disappears. -/
#guard specialize [("d", .bool false)] [L (.conditional (v "d") (L [fn "f" []]) none)] == .ok []

/- Nested conditionals: fields inside a residual branch, and statements inside blocks, loops
and `if` branches, are specialized. -/
#guard specialize [("a", .bool true)]
    [L (.conditional (v "u") (L [L (.conditional (v "a") (L [fn "x" []]) none)]) none),
     fn "f" [I (.block none ⟨[], []⟩ (L [ifAnn (v "a") [I .nop] (some [I .unreachable])])),
             I (.if_ none ⟨[], []⟩ (I .null) (L []) (some (L [ifAnn (v "a") [] none])))]] ==
  .ok [L (.conditional (v "u") (L [fn "x" []]) none),
       fn "f" [I (.block none ⟨[], []⟩ (L [I .nop])),
               I (.if_ none ⟨[], []⟩ (I .null) (L []) (some (L [])))]]

/- Statement conditionals inside a nested residual conditional are spliced too. -/
#guard specialize [("a", .bool false)]
    [fn "f" [ifAnn (v "u") [ifAnn (v "a") [I .nop] (some [I .unreachable, I .nop])] none]] ==
  .ok [fn "f" [ifAnn (v "u") [I .unreachable, I .nop] none]]

/-! ## Byte boundaries

`-D` values and condition strings are OCaml strings, so they compare as bytes. These mirror
`wax cs.wax -f wax -D …` (0.3.0) on `#[if(x = "\xc3\xbf")]` and `#[if(x = "\xff")]`. -/

-- `-D x=ÿ` (UTF-8 `C3 BF`) equals `"\xc3\xbf"` and differs from `"\xff"`.
#guard ev [("x", .string (B "ÿ"))] (.cmp .eq (v "x") (.string (L [0xc3, 0xbf]))) == some .true_
#guard ev [("x", .string (B "ÿ"))] (.cmp .eq (v "x") (.string (L [0xff]))) == some .false_
-- A raw `-D x=\xff` argument (not UTF-8) is kept as bytes and equals `"\xff"`.
#guard parseDefineBytes [0x78, 0x3d, 0xff] == .ok ("x", .string [0xff])
#guard ev [("x", .string [0xff])] (.cmp .eq (v "x") (.string (L [0xff]))) == some .true_
#guard ev [("x", .string [0xff])] (.cmp .eq (v "x") (.string (L [0xc3, 0xbf]))) == some .false_
-- A non-UTF-8 name is never an identifier; a non-UTF-8 value is never a version or boolean.
#guard (parseDefineBytes [0xff, 0x3d, 0x31] matches .error _)
#guard parseDefineBytes [0x76, 0x3d, 0x31, 0x2e, 0x32, 0x2e, 0xff] ==
  .ok ("v", .string [0x31, 0x2e, 0x32, 0x2e, 0xff])
#guard parseDefine "x=ÿ" == parseDefineBytes (B "x=ÿ")

end Silmaril.Wasm.Wax.Full.PreprocessTests
