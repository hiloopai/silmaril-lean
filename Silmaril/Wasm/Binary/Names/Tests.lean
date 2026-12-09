module

import Silmaril.Wasm.Binary.Names.Defs
meta import Silmaril.Wasm.Binary.Names.Defs

/-! # Fixtures for the `name` section reader

Each payload is hand-assembled; the comments say what it contains. `sub id bytes` frames a
subsection with a one-byte size, and `nm s` is a name (length, then UTF-8). -/

namespace Silmaril.Wasm.Binary.Names.Tests

meta section

/-- A name: its byte length, then its UTF-8 bytes (short names only). -/
def nm (s : String) : List UInt8 := s.toUTF8.size.toUInt8 :: s.toUTF8.data.toList

/-- A subsection with a one-byte size. -/
def sub (id : UInt8) (body : List UInt8) : List UInt8 := [id, body.length.toUInt8] ++ body

/-- Read a payload. -/
def rd (bytes : List UInt8) : Except String Report := readNameData ⟨bytes.toArray⟩

/-- The conformance class, or the error. -/
def cls (bytes : List UInt8) : String :=
  match rd bytes with
  | .ok r => match r.conformance with
    | .standard => "standard" | .extended => "extended" | .partial_ => "partial"
  | .error _ => "error"

/-- The names read (empty on error). -/
def names (bytes : List UInt8) : NameSection :=
  match rd bytes with
  | .ok r => r.names
  | .error _ => {}

/-- The issues (empty on error). -/
def issues (bytes : List UInt8) : List Issue :=
  match rd bytes with
  | .ok r => r.issues
  | .error _ => []

/-! ## Positive -/

-- The empty payload.
#guard cls [] == "standard"
-- Module name.
#guard cls (sub 0 (nm "m")) == "standard"
#guard (names (sub 0 (nm "m"))).module == some "m"
-- Function names 0 ↦ a, 1 ↦ b.
#guard (names (sub 1 ([2] ++ [0] ++ nm "a" ++ [1] ++ nm "b"))).funcs == [(0, "a"), (1, "b")]
-- Local names of function 3: 0 ↦ x, 1 ↦ y.
#guard (names (sub 2 ([1, 3, 2, 0] ++ nm "x" ++ [1] ++ nm "y"))).locals ==
  [(3, [(0, "x"), (1, "y")])]
-- All standard subsections, in order.
#guard cls (sub 0 (nm "m") ++ sub 1 ([1, 0] ++ nm "f") ++ sub 2 [1, 0, 1, 0, 1, 0x78] ++
  sub 4 ([1, 0] ++ nm "t") ++ sub 10 ([1, 0, 1, 0] ++ nm "fld") ++ sub 11 ([1, 0] ++ nm "e")) ==
  "standard"
-- Extended subsections (labels 3, globals 7) are read and classified `extended`.
#guard cls (sub 3 ([1, 0, 1, 0] ++ nm "l") ++ sub 7 ([1, 0] ++ nm "g")) == "extended"
#guard (names (sub 3 ([1, 0, 1, 0] ++ nm "l") ++ sub 7 ([1, 0] ++ nm "g"))).globals == [(0, "g")]
-- Sparse indices are fine.
#guard (names (sub 1 ([2, 5] ++ nm "a" ++ [0x80, 0x01] ++ nm "b"))).funcs == [(5, "a"), (128, "b")]
-- The empty name is kept (the allocator treats it as absent).
#guard (names (sub 0 [0])).module == some ""
-- Duplicate names for different indices are allowed.
#guard cls (sub 1 ([2, 0] ++ nm "a" ++ [1] ++ nm "a")) == "standard"
-- A non-minimal subsection size.
#guard cls ([0x00, 0x82, 0x00] ++ nm "m") == "standard"
-- Non-ASCII names.
#guard (names (sub 0 (nm "größe"))).module == some "größe"
#guard (names (sub 1 ([1, 0] ++ nm "λ_𝔽"))).funcs == [(0, "λ_𝔽")]

/-! ## Skipped subsections -/

-- Unknown id 12 between two known ones: skipped, the others kept.
#guard issues (sub 0 (nm "m") ++ sub 12 [1, 2, 3] ++ sub 1 ([1, 0] ++ nm "f")) ==
  [.unknownId 12 4]
#guard (names (sub 0 (nm "m") ++ sub 12 [1, 2, 3] ++ sub 1 ([1, 0] ++ nm "f"))).funcs ==
  [(0, "f")]
-- A repeated subsection: the first wins.
#guard issues (sub 1 ([1, 0] ++ nm "a") ++ sub 1 ([1, 0] ++ nm "b")) == [.outOfOrder 1 6]
#guard (names (sub 1 ([1, 0] ++ nm "a") ++ sub 1 ([1, 0] ++ nm "b"))).funcs == [(0, "a")]
-- Out of order: types (4) then functions (1); functions skipped.
#guard (names (sub 4 ([1, 0] ++ nm "t") ++ sub 1 ([1, 0] ++ nm "f"))).funcs == []
#guard cls (sub 4 ([1, 0] ++ nm "t") ++ sub 1 ([1, 0] ++ nm "f")) == "partial"
-- Indices not increasing: malformed, skipped; the module name is still read.
#guard (names (sub 0 (nm "m") ++ sub 1 ([2, 1] ++ nm "a" ++ [0] ++ nm "b"))).module == some "m"
#guard (names (sub 0 (nm "m") ++ sub 1 ([2, 1] ++ nm "a" ++ [0] ++ nm "b"))).funcs == []
#guard cls (sub 1 ([2, 1] ++ nm "a" ++ [1] ++ nm "b")) == "partial"
-- Repeated inner index in an indirect map.
#guard cls (sub 2 ([1, 0, 2, 0] ++ nm "x" ++ [0] ++ nm "y")) == "partial"
-- Invalid UTF-8 (a lone continuation byte, an overlong form, a surrogate).
#guard cls (sub 0 [1, 0x80]) == "partial"
#guard cls (sub 0 [2, 0xC0, 0x80]) == "partial"
#guard cls (sub 0 [3, 0xED, 0xA0, 0x80]) == "partial"
-- Bytes left over inside a subsection.
#guard cls (sub 0 (nm "m" ++ [0])) == "partial"
-- A vector count past the subsection.
#guard cls (sub 1 [5, 0]) == "partial"
-- A shape mismatch: id 0 holding a name map.
#guard cls (sub 0 ([1, 0] ++ nm "m")) == "partial"
-- A malformed subsection still counts as seen: a later repeat is out of order.
#guard issues (sub 1 [5, 0] ++ sub 1 ([1, 0] ++ nm "f")) ==
  [.malformed 1 0 "decoder: vector count 5 exceeds the input (at byte 1)", .outOfOrder 1 4]

/-! ## Broken framing (the whole payload is rejected) -/

-- The size runs past the payload.
#guard cls [0x01, 0x09, 0x00] == "error"
-- A truncated size.
#guard cls [0x01] == "error"
#guard cls [0x01, 0x80] == "error"
-- A size LEB128 longer than five bytes.
#guard cls [0x01, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00] == "error"

/-! ## Modules -/

def header : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- A custom section with the given name and payload (one-byte sizes). -/
def custom (name : String) (payload : List UInt8) : List UInt8 :=
  let body := nm name ++ payload
  [0x00, body.length.toUInt8] ++ body

/-- A type section with one `[] → []` function type. -/
def typeSec : List UInt8 := [0x01, 0x04, 0x01, 0x60, 0x00, 0x00]

def mod (bytes : List UInt8) : Except String ModuleNames := readModuleNames ⟨bytes.toArray⟩

def modNames (bytes : List UInt8) : NameSection :=
  match mod bytes with
  | .ok m => m.names
  | .error _ => {}

def modIssues (bytes : List UInt8) : List ModuleIssue :=
  match mod bytes with
  | .ok m => m.issues
  | .error _ => []

def modOk (bytes : List UInt8) : Bool :=
  match mod bytes with
  | .ok _ => true
  | .error _ => false

/-- The Core decoder accepts the module (the name section does not change that). -/
def coreOk (bytes : List UInt8) : Bool := (Binary.Core.decode? ⟨bytes.toArray⟩).isSome

-- No name section.
#guard modOk header && modNames header == {} && modIssues header == []
-- A name section after the type section; another custom section is ignored.
#guard (modNames (header ++ typeSec ++ custom "other" [1, 2] ++
  custom "name" (sub 0 (nm "m")))).module == some "m"
#guard coreOk (header ++ typeSec ++ custom "other" [1, 2] ++ custom "name" (sub 0 (nm "m")))
-- A second name section is ignored and reported.
#guard modIssues (header ++ custom "name" (sub 0 (nm "a")) ++ custom "name" (sub 0 (nm "b"))) ==
  [.extraNameSection 19]
#guard (modNames (header ++ custom "name" (sub 0 (nm "a")) ++ custom "name" (sub 0 (nm "b")))).module ==
  some "a"
-- A name section before a non-custom section: read, and reported.
#guard modIssues (header ++ custom "name" (sub 0 (nm "m")) ++ typeSec) == [.notLast 8]
#guard (modNames (header ++ custom "name" (sub 0 (nm "m")) ++ typeSec)).module == some "m"
-- Broken subsection framing: no names, the module is still read (and still decodes).
#guard modOk (header ++ typeSec ++ custom "name" [0x01, 0x09])
#guard (modNames (header ++ typeSec ++ custom "name" [0x01, 0x09])).funcs == []
#guard coreOk (header ++ typeSec ++ custom "name" [0x01, 0x09])
-- Broken module framing: rejected, as `decode?` rejects it.
#guard !modOk (header.take 7)
#guard !modOk (header ++ [0x01, 0x09, 0x00])
#guard !coreOk (header ++ [0x01, 0x09, 0x00])

end

end Silmaril.Wasm.Binary.Names.Tests
