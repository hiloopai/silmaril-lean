module

import Silmaril.Dwarf.Info.Thms

/-! # Kernel-reduced clients for the unit decoder and catalog -/

open Silmaril.Dwarf.Info

deriving instance DecidableEq for Except

/-- Two DWARF32 v5 units. The variable refers to the second unit's base type
at 32. Byte 33 is its byte size, byte 34 closes the tree. -/
private def sections (form pos : UInt8) : Sections
  | .info => some ⟨#[15, 0, 0, 0, 5, 0, 1, 8, 0, 0, 0, 0, 3, 1, pos, 0, 0, 0, 0,
                     12, 0, 0, 0, 5, 0, 1, 8, 0, 0, 0, 0, 3, 4, 4, 0]⟩
  | .abbrev => some ⟨#[1, 0x34, 0, 0x49, form, 0, 0,
                       3, 0x11, 1, 0, 0, 4, 0x24, 0, 0x0b, 0x0b, 0, 0, 0]⟩
  | _ => none

private def tryLink (form pos : UInt8) : Except Error Unit := do
  let us ← decode .standard .little (sections form pos) 0 .info
  ({ units := us } : Catalog).checkLinks

example : tryLink 0x10 32 = .ok () := by decide +kernel
example : tryLink 0x10 19 = .error (.missing "DIE start") := by decide +kernel
example : tryLink 0x10 33 = .error (.missing "DIE start") := by decide +kernel
example : tryLink 0x10 34 = .error (.missing "DIE start") := by decide +kernel
example : tryLink 0x10 35 = .error (.missing "target unit") := by decide +kernel
example : tryLink 0x13 32 = .error (.missing "DIE start") := by decide +kernel
example : tryLink 0x06 32 = .error (.invalid "attribute class") := by decide +kernel

/-- A v4 big-endian type unit. The primary offset is relative to the header. -/
private def types (primary : UInt8) : Sections
  | .types => some ⟨#[0, 0, 0, 22, 0, 4, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, primary, 1, 2, 0]⟩
  | .abbrev => some ⟨#[1, 0x41, 1, 0, 0, 2, 0x24, 0, 0, 0, 0]⟩
  | _ => none

private def typePos (primary : UInt8) (duplicate : Bool) : Except Error Nat := do
  let us ← decode .standard .big (types primary) 0 .types
  let cat : Catalog := { units := if duplicate then us ++ us else us }
  return (← cat.lookup (.primary 0 7)).die.pos

example : typePos 24 false = .ok 24 := by decide +kernel
example : typePos 24 true = .error (.ambiguous "target unit") := by decide +kernel
example : (typePos 23 false).isOk = false := by decide +kernel
example : (typePos 25 false).isOk = false := by decide +kernel

private def cu (abbr payload : List UInt8) : Except Error (List DebugUnit) :=
  let header : List UInt8 := [UInt8.ofNat (8 + payload.length), 0, 0, 0, 5, 0, 1, 8, 0, 0, 0, 0]
  let input : Sections
    | .info => some ⟨(header ++ payload).toArray⟩
    | .abbrev => some ⟨abbr.toArray⟩
    | _ => none
  decode .standard .little input 0 .info

private def constant (abbr payload : List UInt8) : Except Error (Option Value) :=
  (cu abbr payload).map fun us => (us.head?.bind (·.root.attribute 0x13)).map Attribute.value

-- Issue 221114.1 distinguishes which section supplies the signed constant.
example : constant [1, 0x11, 0, 0x13, 0x21, 0x7f, 0, 0, 0] [1] =
    .ok (some (.signed (-1))) := by decide +kernel
example : constant [1, 0x11, 0, 0x13, 0x16, 0, 0, 0] [1, 0x16, 0x21, 0x7e] =
    .ok (some (.signed (-2))) := by decide +kernel
example : attributeClass .standard .v5 0x7f 0x13 = some .reference := by decide +kernel
example : attributeClass .standard .v5 0x7f 0x18 = none := by decide +kernel
example : attributeClass .standard .v4 0x2117 0x19 = none := by decide +kernel
example : attributeClass .gnuFlags .v4 0x2117 0x19 = some .flag := by decide +kernel
example : attributeClass .standard .v4 0x2134 0x19 = none := by decide +kernel
example : attributeClass .gnuFlags .v4 0x2134 0x0c = some .flag := by decide +kernel
example : attributeClass .gnuFlags .v4 0x2134 0x19 = some .flag := by decide +kernel
example : attributeClass .gnuFlags .v4 0x2134 0x0b = none := by decide +kernel

example : (cu [1, 0x11, 1, 0, 0, 0] [1]).isOk = false := by decide +kernel
example : (cu [1, 0x11, 0, 0, 0, 0] [1, 0]).isOk = false := by decide +kernel
example : (cu [1, 0x11, 0, 0, 0, 0] [1, 1]).isOk = false := by decide +kernel
example : (cu [1, 0x11, 0, 0, 0, 1, 0x11, 0, 0, 0, 0] [1]).isOk = false := by decide +kernel
example : (cu [1, 0x11, 0, 3, 8, 3, 8, 0, 0, 0] [1, 0, 0]).isOk = false := by decide +kernel
example : (cu [1, 0x11, 0, 3, 8, 0, 0, 0] [1, 1]).isOk = false := by decide +kernel
example : (cu [1, 0x11, 0, 3, 2, 0, 0, 0] [1]).isOk = false := by decide +kernel

private def pair (checksum : UInt8) : Except Error Nat := do
  let a ← decodeSupplement .little 10 ⟨#[5, 0, 0, 120, 0, 1, 42]⟩
  let b ← decodeSupplement .little 11 ⟨#[5, 0, 1, 0, 1, checksum]⟩
  ({ units := [], supplements := [a, b] } : Catalog).supplementFor 10

example : pair 42 = .ok 11 := by decide +kernel
example : pair 43 = .error (.missing "supplement checksum") := by decide +kernel

private def viaSupplement (dup : Bool) : Except Error Nat := do
  let a ← decodeSupplement .little 10 ⟨#[5, 0, 0, 120, 0, 1, 42]⟩
  let b ← decodeSupplement .little 11 ⟨#[5, 0, 1, 0, 1, 42]⟩
  let us ← decode .standard .little (sections 0x1c 32) 10 .info
  let vs ← decode .standard .little (sections 0x10 32) 11 .info
  let cat : Catalog := ⟨us ++ vs, if dup then [a, b, b] else [a, b]⟩
  cat.checkLinks
  return (← cat.resolve ⟨10, .info, 0⟩ (.supplementary 32)).owner.header.id.objectId

example : viaSupplement false = .ok 11 := by decide +kernel
example : viaSupplement true = .error (.ambiguous "supplement checksum") := by decide +kernel

/-- Two contiguous DWARF32 arrays, each with one string offset. -/
private def tables : Sections
  | .strOffsets => some ⟨#[8, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0,
                           8, 0, 0, 0, 5, 0, 0, 0, 1, 0, 0, 0]⟩
  | .str => some ⟨#[97, 98, 0, 99]⟩
  | _ => none

private def indexed (base i : Nat) : Except Error (List UInt8) := do
  let h : Header := ⟨⟨0, .info, 0⟩, .v5, .dwarf32, 8, 0, .compile, 17⟩
  let root : Die := ⟨12, 17, none, 1, 0x11, false, [⟨0x72, 0x17, .unsigned base⟩]⟩
  let u : DebugUnit := ⟨h, root, []⟩
  let ctx : Context := ⟨{ units := [u] }, (fun _ => tables), .little⟩
  ctx.string u ⟨3, 0x25, .unsigned i⟩

example : indexed 8 0 = .ok [97, 98] := by decide +kernel
example : indexed 20 0 = .ok [98] := by decide +kernel
example : indexed 8 3 = .error (.wire .truncated) := by decide +kernel
example : indexed 9 0 = .error (.missing "string offsets base") := by decide +kernel
example : stringAt tables ⟨.str, 2⟩ = .ok [] := by decide +kernel
example : stringAt tables ⟨.str, 3⟩ = .error (.wire .truncated) := by decide +kernel
example : stringAt tables ⟨.str, 4⟩ = .error (.wire .badOffset) := by decide +kernel
example : stringAt tables ⟨.lineStr, 0⟩ = .error (.wire .missingSection) := by decide +kernel

/-- A directly named subprogram with one formal parameter. -/
private def functionBytes (typePos : UInt8) : Sections
  | .info => some ⟨#[21, 0, 0, 0, 5, 0, 1, 1, 0, 0, 0, 0,
                     1, 2, 102, 0, 32, typePos, 3, 21, 0, 4, 4, 5, 0]⟩
  | .abbrev => some ⟨#[1, 0x11, 1, 0, 0, 2, 0x2e, 1, 3, 8, 0x11, 1, 0x49, 0x11, 0, 0,
                       3, 5, 0, 0x49, 0x11, 0, 0, 4, 0x24, 0, 0x0b, 0x0b, 0x3e, 0x0b, 0, 0, 0]⟩
  | _ => none

private def compareFunction (typePos : UInt8) (params : List Scalar) : Except Error Unit := do
  let sections := functionBytes typePos
  let us ← decode .standard .little sections 0 .info
  let ctx : Context := ⟨{ units := us }, (fun _ => sections), .little⟩
  ctx.validateSignature ⟨0, .info, 0⟩ 13 ⟨[102], ⟨4, 5⟩, params⟩

example : compareFunction 21 [⟨4, 5⟩] = .ok () := by decide +kernel
example : compareFunction 21 [] = .error (.mismatch "subprogram signature") := by decide +kernel
example : compareFunction 22 [] = .error (.missing "DIE start") := by decide +kernel

/-- A concrete instance at 24 uses the abstract function at 13. Its
parameter must refer to the parameter at 18. The type at 21 is a valid
DIE boundary but fails the correspondence check. -/
private def inherited (origin : UInt8) : Except Error Unit := do
  let input : Sections
    | .info => some ⟨#[27, 0, 0, 0, 5, 0, 1, 1, 0, 0, 0, 0,
                       1, 2, 102, 0, 1, 21, 3, 21, 0, 4, 4, 5, 5, 13, 32, 6, origin, 0, 0]⟩
    | .abbrev => some ⟨#[1, 0x11, 1, 0, 0, 2, 0x2e, 1, 3, 8, 0x20, 0x0b, 0x49, 0x11, 0, 0,
                         3, 5, 0, 0x49, 0x11, 0, 0, 4, 0x24, 0, 0x0b, 0x0b, 0x3e, 0x0b, 0, 0,
                         5, 0x2e, 1, 0x31, 0x11, 0x11, 1, 0, 0, 6, 5, 0, 0x31, 0x11, 0, 0, 0]⟩
    | _ => none
  let us ← decode .standard .little input 0 .info
  let ctx : Context := ⟨{ units := us }, (fun _ => input), .little⟩
  ctx.catalog.checkLinks
  ctx.validateSignature ⟨0, .info, 0⟩ 24 ⟨[102], ⟨4, 5⟩, [⟨4, 5⟩]⟩

example : inherited 18 = .ok () := by decide +kernel
example : inherited 21 = .error (.unsupported "abstract signature" 24) := by decide +kernel
