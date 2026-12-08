module

import Silmaril.Formats.Sqlite.Jsonb.Thms
meta import Silmaril.Formats.Sqlite.Jsonb.Defs
meta import Silmaril.Formats.Bytes

/-! # Executable tests against SQLite 3.54.1 raw JSONB vectors

Every byte vector below was captured directly from the vendored SQLite 3.54.1
amalgamation (`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`).
-/

namespace Silmaril.Formats.Sqlite.Jsonb.Tests

open Silmaril.Formats.Sqlite.Jsonb

private meta def bytes (xs : List UInt8) : Bytes := Bytes.ofList xs
private meta def utf8 (s : String) : Bytes := ⟨s.toUTF8⟩

/-! ## Canonical vectors matching `hex(jsonb(...))` in SQLite 3.54.1 -/

#guard encode .null == bytes [0x00]
#guard encode (.bool true) == bytes [0x01]
#guard encode (.bool false) == bytes [0x02]
#guard encode (.int (utf8 "0")) == bytes [0x13, 0x30]
#guard encode (.int (utf8 "-42")) == bytes [0x33, 0x2d, 0x34, 0x32]
#guard encode (.int5 (utf8 "0x1a")) == bytes [0x44, 0x30, 0x78, 0x31, 0x61]
#guard encode (.int5 (utf8 "-0xFF")) == bytes [0x54, 0x2d, 0x30, 0x78, 0x46, 0x46]
#guard encode (.float (utf8 "3.14")) == bytes [0x45, 0x33, 0x2e, 0x31, 0x34]
#guard encode (.float (utf8 "1e-5")) == bytes [0x45, 0x31, 0x65, 0x2d, 0x35]
#guard encode (.float5 (utf8 ".5")) == bytes [0x26, 0x2e, 0x35]
#guard encode (.float5 (utf8 "1.")) == bytes [0x26, 0x31, 0x2e]
#guard encode (.text .text (utf8 "")) == bytes [0x07]
#guard encode (.text .text (utf8 "hi")) == bytes [0x27, 0x68, 0x69]
#guard encode (.text .text (utf8 "a'b")) == bytes [0x37, 0x61, 0x27, 0x62]
#guard encode (.text .text (utf8 "0123456789ab")) ==
  bytes [0xc7, 0x0c, 0x30, 0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x61, 0x62]
#guard encode (.text .textJ (utf8 "a\\nb")) == bytes [0x48, 0x61, 0x5c, 0x6e, 0x62]
#guard encode (.text .textJ (utf8 "\\u0041")) == bytes [0x68, 0x5c, 0x75, 0x30, 0x30, 0x34, 0x31]
#guard encode (.text .text5 (utf8 "a\\'b")) == bytes [0x49, 0x61, 0x5c, 0x27, 0x62]
#guard encode (.text .text5 (utf8 "\\x41")) == bytes [0x49, 0x5c, 0x78, 0x34, 0x31]
#guard encode (.array []) == bytes [0x0b]
#guard encode (.array [.int (utf8 "1"), .int (utf8 "2"), .int (utf8 "3")]) ==
  bytes [0x6b, 0x13, 0x31, 0x13, 0x32, 0x13, 0x33]
#guard encode (.object []) == bytes [0x0c]
-- `{"b":2,"a":1,"b":3}` preserves member order and duplicate `"b"` key:
#guard encode (.object [
    (⟨.text, utf8 "b"⟩, .int (utf8 "2")),
    (⟨.text, utf8 "a"⟩, .int (utf8 "1")),
    (⟨.text, utf8 "b"⟩, .int (utf8 "3"))
  ]) ==
  bytes [0xcc, 0x0c, 0x17, 0x62, 0x13, 0x32, 0x17, 0x61, 0x13, 0x31, 0x17, 0x62, 0x13, 0x33]

/-! ## Non-minimal payload-size headers & canonical vs strict decoding -/

-- Non-minimal `INT` "5" in 1-byte, 2-byte, 4-byte, and 8-byte header forms:
#guard decode (bytes [0xc3, 0x01, 0x35]) == .ok (.int (utf8 "5"))
#guard decode (bytes [0xd3, 0x00, 0x01, 0x35]) == .ok (.int (utf8 "5"))
#guard decode (bytes [0xe3, 0x00, 0x00, 0x00, 0x01, 0x35]) == .ok (.int (utf8 "5"))
#guard decode (bytes [0xf3, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x35]) ==
  .ok (.int (utf8 "5"))
#guard decodeCanonical (bytes [0xc3, 0x01, 0x35]) ==
  .error (.nonCanonicalHeader 0 .u8 1)
#guard decodeCanonical (bytes [0x13, 0x35]) == .ok (.int (utf8 "5"))

/-! ## Observed SQLite 3.54.1 quirks and validity-level separation -/

-- Quirk 2: non-minimal `NULL` (`0xC0 0x00`) passes `json_valid(_, 4)` but fails `json_valid(_, 8)`:
#guard checkSuperficial (bytes [0xc0, 0x00]) == true
#guard checkStrict maxDepth (bytes [0xc0, 0x00]) == false
#guard decode (bytes [0xc0, 0x00]) == .error (.invalidAtomicHeader .null 2 0 0)

-- Quirk 3: leading zeros in `JSONB_INT` (`"00"`) pass `json_valid(_, 8)`:
#guard checkStrict maxDepth (bytes [0x23, 0x30, 0x30]) == true
#guard decode (bytes [0x23, 0x30, 0x30]) == .ok (.int (utf8 "00"))

-- Quirk 5: `JSONB_TEXTRAW` accepts arbitrary unescaped/non-UTF-8 bytes:
#guard checkStrict maxDepth (bytes [0x3a, 0x61, 0x22, 0x62]) == true
#guard checkStrict maxDepth (bytes [0x2a, 0xff, 0xfe]) == true

-- Quirk 6: `JSONB_TEXT5` `\xZZ` passes `json_valid(_, 8)` in SQLite 3.54.1:
#guard checkStrict maxDepth (bytes [0x49, 0x5c, 0x78, 0x5a, 0x5a]) == true

-- Superficial vs strict separation on malformed objects:
#guard checkSuperficial (bytes [0x2c, 0x17, 0x61]) == true
#guard checkStrict maxDepth (bytes [0x2c, 0x17, 0x61]) == false
#guard decode (bytes [0x2c, 0x17, 0x61]) == .error (.oddObjectElements 3)

#guard checkSuperficial (bytes [0x4c, 0x13, 0x31, 0x13, 0x32]) == true
#guard checkStrict maxDepth (bytes [0x4c, 0x13, 0x31, 0x13, 0x32]) == false
#guard decode (bytes [0x4c, 0x13, 0x31, 0x13, 0x32]) == .error (.nonTextObjectKey .int 1)

-- Reserved tag 13 rejected at both levels:
#guard checkSuperficial (bytes [0x0d]) == false
#guard checkStrict maxDepth (bytes [0x0d]) == false
#guard decode (bytes [0x0d]) == .error (.reservedTag 13 0)

-- 8-byte header with nonzero upper 32 bits rejected (`payloadSizeOverflow`):
#guard decode (bytes [0xf7, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00]) ==
  .error (.payloadSizeOverflow 0)

-- Trailing bytes rejected:
#guard decode (bytes [0x00, 0x00]) == .error (.trailingBytes 1 2)

-- Deeply nested single-element arrays (`[[[]]]`):
#guard encode (.array [.array [.array []]]) == bytes [0x2b, 0x1b, 0x0b]
#guard decode (bytes [0x2b, 0x1b, 0x0b]) == .ok (.array [.array [.array []]])
#guard decodeCanonical (bytes [0x2b, 0x1b, 0x0b]) == .ok (.array [.array [.array []]])

end Silmaril.Formats.Sqlite.Jsonb.Tests
