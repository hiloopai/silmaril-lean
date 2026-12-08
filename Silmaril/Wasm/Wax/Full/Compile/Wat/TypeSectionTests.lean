module

import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Wat.Portable.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Wat.Portable.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs

/-! # Portable WAT, F1: the type section in binary index order, on constructed IR

The checks, for `Wat.TypeSection.hoist` and `Wat.Portable.render`:
- **tags before functions** (the shape of `tests/wax-full/cases/exceptions/tag_decls.wax`):
  the three implicit types come first, in the binary's order — the function's
  `(param i32)` before the tags' `()` and `(param i32 f64)` — then the fields unchanged;
- **an explicit type written after a function** is hoisted before it, ahead of the
  implicit types, so it keeps index 0;
- **a recursion group** is hoisted whole, with its names;
- **every inline use matches an explicit type:** no type is added;
- **a reference to a named type** is spelled `$s`, as the inline use is;
- **the binary is unchanged:** `Resolve.module_` and the writer give the same bytes
  before and after `hoist`, so the added types are exactly the binary's implicit types
  and the hoisted ones keep their indices;
- **upstream parity of the rest:** `Wat.renderModule .plain` of the original module is
  unchanged (it is still upstream's `--desugar` text), and the portable rendering has
  the same non-type lines in the same order.

That `wasm-tools` reassembles the WAT to the same sections is checked outside Lean, by
the conformance harness (`--wat --wat-arg=--desugar --wat-arg=--portable`). -/

namespace Silmaril.Wasm.Wax.Full.Wat.TypeSectionTests

meta section

open Target Target.Text

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

def plain (m : Target.Text.Module) : String :=
  match renderModule .plain m with
  | .ok s => s
  | .error e => "error: " ++ e

def portable (m : Target.Text.Module) : String :=
  match Portable.render {} m with
  | .ok s => s
  | .error e => "error: " ++ e

def bytes (m : Target.Text.Module) : String :=
  match Resolve.module_ {} m >>= Binary.outputBytes with
  | .ok b => hex b.toList
  | .error e => "error: " ++ e

def hoisted (m : Target.Text.Module) : Target.Text.Module :=
  match TypeSection.hoist {} m with
  | .ok m => m
  | .error _ => { fields := [] }

/-- The lines that are not type definitions, in order. -/
def nonType (s : String) : List String :=
  (s.splitOn "\n").filter fun l => !l.startsWith "(type " && !l.startsWith "(rec"

def v (s : String) : TIdx := .id s
def sig (ps : List TValType) (rs : List TValType := []) : TTypeUse :=
  (none, some ⟨(ps.map fun t => (none, t)).toArray, rs.toArray⟩)
def funcT (ps : List TValType) (rs : List TValType := []) : Target.SubType TIdx String :=
  { typ := .func ⟨(ps.map fun t => (none, t)).toArray, rs.toArray⟩, supertype := none,
    final := true }

def tagDecls : Target.Text.Module where
  fields := [
    .tag (some "stop") (sig []) ["stop"],
    .tag (some "overflow") (sig [.i32]) ["overflow"],
    .tag (some "pair") (sig [.i32, .f64]) ["pair"],
    .func (some "raise") (none, some ⟨#[(some "k", .i32)], #[]⟩)
      [] [.localGet (v "k"), .throw (v "overflow")] ["raise"] none]

def tagDeclsPlain : String := r#"(tag $stop (export "stop"))
(tag $overflow (export "overflow") (param i32))
(tag $pair (export "pair") (param i32 f64))
(func $raise (export "raise") (param $k i32)
  local.get $k
  throw $overflow
)
"#

def tagDeclsPortable : String := r#"(type (func (param i32)))
(type (func))
(type (func (param i32 f64)))
(tag $stop (export "stop"))
(tag $overflow (export "overflow") (param i32))
(tag $pair (export "pair") (param i32 f64))
(func $raise (export "raise") (param $k i32)
  local.get $k
  throw $overflow
)
"#

#guard plain tagDecls == tagDeclsPlain
#guard portable tagDecls == tagDeclsPortable
#guard !(bytes tagDecls).startsWith "error"
#guard bytes (hoisted tagDecls) == bytes tagDecls
#guard nonType (portable tagDecls) == nonType (plain tagDecls)

/-- An explicit type after a function that also needs an implicit type. -/
def lateType : Target.Text.Module where
  fields := [
    .func (some "f") (sig [.i64] [.i64]) [] [.localGet (.num 0)] ["f"] none,
    .types #[(some "t", funcT [.i32])],
    .func (some "g") ((some (v "t")), none) [] [] [] none]

#guard portable lateType == r#"(type $t (func (param i32)))
(type (func (param i64) (result i64)))
(func $f (export "f") (param i64) (result i64)
  local.get 0
)
(func $g (type $t))
"#
#guard bytes (hoisted lateType) == bytes lateType
#guard nonType (portable lateType) == nonType (plain lateType)

/-- A recursion group is hoisted whole, after the type it follows. -/
def recGroup : Target.Text.Module where
  fields := [
    .types #[(some "a", funcT [.i32])],
    .func (some "f") (sig [.f32]) [] [] [] none,
    .types #[(some "b", funcT [.i64]), (some "c", funcT [.f64])]]

#guard bytes (hoisted recGroup) == bytes recGroup
#guard plain { fields := (hoisted recGroup).fields.take 2 } ==
  plain { fields := recGroup.fields.filter (· matches .types _) }
#guard (hoisted recGroup).fields.length == recGroup.fields.length + 1
#guard nonType (portable recGroup) == nonType (plain recGroup)

/-- Every inline use matches an explicit type: nothing is added. -/
def allExplicit : Target.Text.Module where
  fields := [
    .types #[(some "t", funcT [.i32])],
    .tag (some "e") (sig [.i32]) [],
    .func (some "f") (sig [.i32]) [] [] [] none]

#guard (hoisted allExplicit).fields.length == allExplicit.fields.length
#guard portable allExplicit == plain allExplicit
#guard bytes (hoisted allExplicit) == bytes allExplicit

/-- An added type that refers to a named type spells it `$s`, as the inline use does;
`wasm-tools` would not match `(ref null 0)` against it. -/
def refParam : Target.Text.Module where
  fields := [
    .types #[(some "s", { typ := .struct #[], supertype := none, final := true })],
    .func (some "f") (sig [.ref ⟨true, .type (v "s")⟩] [.i32]) [] [.const (.i32 "0")] [] none]

#guard ((portable refParam).splitOn "\n").take 2 ==
  ["(type $s (struct))", "(type (func (param (ref null $s)) (result i32)))"]
#guard bytes (hoisted refParam) == bytes refParam

/-! ## Adversarial spellings: index preservation of inline uses

A reader resolves an inline use to the first defined function type *spelled* the same way;
the resolver compares resolved signatures. Each fixture below makes the two disagree, or
nearly. Its portable WAT (`<fx>Portable`) and bytes (`<fx>Hex`) are pinned here, and
`tests/wax-full/text/modules.py` (item 14) checks that the pinned `wasm-tools` reads the
text back to the same non-custom sections. -/

/-- `(ref $t)` and `(ref 0)` name the same type: one implicit type for both uses. Its
declaration is spelled `$t`, so `$g`'s use, spelled `0`, is pinned to `(type 1)`. -/
def mixedRefs : Target.Text.Module where
  fields := [
    .types #[(some "t", { typ := .struct #[], supertype := none, final := true })],
    .func (some "f") (sig [.ref ⟨false, .type (v "t")⟩]) [] [] ["f"] none,
    .func (some "g") (sig [.ref ⟨false, .type (.num 0)⟩]) [] [] ["g"] none]

def mixedRefsPortable : String := r#"(type $t (struct))
(type (func (param (ref $t))))
(func $f (export "f") (param (ref $t)))
(func $g (export "g") (type 1) (param (ref 0)))
"#

def mixedRefsHex : String := r#"0061736d010000000108025f006001640000030302010107090201660000016700010a070202000b02000b0014046e616d65010702000166010167040401000174"#

#guard portable mixedRefs == mixedRefsPortable
#guard bytes mixedRefs == mixedRefsHex
#guard bytes (hoisted mixedRefs) == mixedRefsHex

/-- Two explicit types with the same signature: both readers take the first. Nothing is
pinned, and the explicit `(type $b)` use stays. -/
def dupExplicit : Target.Text.Module where
  fields := [
    .types #[(some "a", funcT [.i32])],
    .types #[(some "b", funcT [.i32])],
    .func (some "f") (sig [.i32]) [] [] ["f"] none,
    .func (some "g") (some (v "b"), none) [] [] ["g"] none]

def dupExplicitPortable : String := r#"(type $a (func (param i32)))
(type $b (func (param i32)))
(func $f (export "f") (param i32))
(func $g (export "g") (type $b))
"#

def dupExplicitHex : String := r#"0061736d0100000001090260017f0060017f00030302000107090201660000016700010a070202000b02000b0017046e616d65010702000166010167040702000161010162"#

#guard portable dupExplicit == dupExplicitPortable
#guard bytes dupExplicit == dupExplicitHex
#guard bytes (hoisted dupExplicit) == dupExplicitHex

/-- The signature of a member of a two-type recursion group, which the resolver does not
reuse (it is not alone in its group): it interns a new type 2. The first type spelled
`(func (param i32))` in the text is the group member, which a reader does not match either
(only a type alone in its group, final and without a supertype is matched), so the use is
not pinned. `modules.py` item 14 checks that `wasm-tools` 1.262 reads it back as type 2. -/
def recShadow : Target.Text.Module where
  fields := [
    .types #[(some "r", funcT [.i32]), (some "s", { typ := .struct #[], supertype := none, final := true })],
    .func (some "f") (sig [.i32]) [] [] ["f"] none]

def recShadowPortable : String := r#"(rec (type $r (func (param i32))) (type $s (struct)))
(type (func (param i32)))
(func $f (export "f") (param i32))
"#

def recShadowHex : String := r#"0061736d01000000010d024e0260017f005f0060017f0003020102070501016600000a040102000b0014046e616d65010401000166040702000172010173"#

#guard portable recShadow == recShadowPortable
#guard bytes recShadow == recShadowHex
#guard bytes (hoisted recShadow) == recShadowHex

/-- Block parameters and `call_indirect` spelled by number, against a type spelled by name. -/
def blockAndIndirect : Target.Text.Module where
  fields := [
    .types #[(some "t", { typ := .struct #[], supertype := none, final := true })],
    .table (some "tb") ⟨⟨1, none, .i32, none, false⟩, ⟨true, .func⟩⟩ .default [],
    .func (some "f") (sig [.ref ⟨false, .type (v "t")⟩]) [] [] ["f"] none,
    .func (some "h") (sig [.ref ⟨false, .type (v "t")⟩]) []
      [.localGet (.num 0),
       .block none (some (.typeUse (none, some ⟨#[(none, .ref ⟨false, .type (.num 0)⟩)], #[]⟩)))
         [.drop],
       .localGet (.num 0), .const (.i32 "0"),
       .callIndirect (v "tb") (none, some ⟨#[(none, .ref ⟨false, .type (.num 0)⟩)], #[]⟩)]
      ["h"] none]

def blockAndIndirectPortable : String := r#"(type $t (struct))
(type (func (param (ref $t))))
(table $tb 1 funcref)
(func $f (export "f") (param (ref $t)))
(func $h (export "h") (param (ref $t))
  local.get 0
  block (type 1) (param (ref 0))
    drop
  end
  local.get 0
  i32.const 0
  call_indirect $tb (type 1) (param (ref 0))
)
"#

def blockAndIndirectHex : String := r#"0061736d010000000108025f006001640000030302010104040170000107090201660000016800010a140202000b0f00200002011a0b200041001101000b001b046e616d6501070200016601016804040100017405050100027462"#

#guard portable blockAndIndirect == blockAndIndirectPortable
#guard bytes blockAndIndirect == blockAndIndirectHex
#guard bytes (hoisted blockAndIndirect) == blockAndIndirectHex
#guard !blockAndIndirectHex.startsWith "error"
#guard !recShadowHex.startsWith "error" && !dupExplicitHex.startsWith "error"

end

end Silmaril.Wasm.Wax.Full.Wat.TypeSectionTests
