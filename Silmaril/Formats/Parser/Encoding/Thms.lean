module

public import Silmaril.Formats.Parser.Encoding.Defs
public import Silmaril.Formats.Parser.Relation.Thms
import Silmaril.Proofs.Formats.Parser.Encoding

public section

/-!
# Laws of the UTF-8 and UTF-16 pulls

Each decoder is functional, so its pull keeps joins and nonempty meets
(`utf8Pull_inf`, `utf8Pull_iSup`, ...).  `⊤` pulls back to the bytes that
decode.  A UTF-16 pull is the UTF-8 pull reindexed along the transcoding
parser (`utf16Pull_eq_pull_transcode`).  The UTF-8 pull and the UTF-16 pulls
of one string format are different byte formats whenever that format accepts
`"A"` (`utf8Pull_ne_utf16Pull`).
-/

namespace Silmaril.Formats.Parser.Encoding

open Silmaril.Formats.Parser

universe v

variable {A : Type v}

/-! ## Decoders -/

theorem utf8_functional : ParseAST.Functional utf8 := ParseAST.ofPartial_functional _

theorem utf16_functional (e : Silmaril.Formats.Utf16.Endian) : ParseAST.Functional (utf16 e) :=
  ParseAST.ofPartial_functional _

theorem utf16Bom_functional : ParseAST.Functional utf16Bom := ParseAST.ofPartial_functional _

/-- The UTF-8 parser relates exactly the strings to their UTF-8 encodings. -/
theorem utf8_iff (b : List UInt8) (s : String) : utf8 b s ↔ Silmaril.Unicode.utf8 s = b :=
  Silmaril.Unicode.utf8?_eq_some_iff

/-- The UTF-16 parser relates exactly the strings to their UTF-16 encodings. -/
theorem utf16_iff (e : Silmaril.Formats.Utf16.Endian) (b : List UInt8) (s : String) :
    utf16 e b s ↔ Silmaril.Unicode.utf16 (isBig e) s = b :=
  Silmaril.Unicode.utf16?_eq_some_iff _

/-- A little-endian byte-order mark selects UTF-16LE for the rest and is dropped. -/
theorem utf16Bom_little (b : List UInt8) (s : String) :
    utf16Bom (0xFF :: 0xFE :: b) s ↔ utf16 .little b s :=
  Proofs.Formats.Parser.Encoding.utf16Bom_little b s

/-- A big-endian byte-order mark selects UTF-16BE for the rest and is dropped. -/
theorem utf16Bom_big (b : List UInt8) (s : String) :
    utf16Bom (0xFE :: 0xFF :: b) s ↔ utf16 .big b s :=
  Proofs.Formats.Parser.Encoding.utf16Bom_big b s

/-- A single byte is never UTF-16. -/
theorem utf16_odd_one (e : Silmaril.Formats.Utf16.Endian) (x : UInt8) (s : String) :
    ¬ utf16 e [x] s :=
  Proofs.Formats.Parser.Encoding.utf16_odd_one e x s

/-- UTF-8 encoding followed by UTF-8 decoding is the identity carrier parser on strings. -/
theorem encode_comp_utf8 :
    ParseAST.comp (ParseAST.graph Silmaril.Unicode.utf8) utf8 = ParseAST.ident :=
  Proofs.Formats.Parser.Encoding.encode_comp_utf8

/-! ## Pulls of string formats -/

theorem utf8Pull_iff (R : StringParse A) (b : List UInt8) (a : A) :
    utf8Pull R b a ↔ ∃ s, Silmaril.Unicode.utf8 s = b ∧ R s a :=
  Proofs.Formats.Parser.Encoding.utf8Pull_iff R b a

theorem utf16Pull_iff (e : Silmaril.Formats.Utf16.Endian) (R : StringParse A)
    (b : List UInt8) (a : A) :
    utf16Pull e R b a ↔ ∃ s, Silmaril.Unicode.utf16 (isBig e) s = b ∧ R s a :=
  Proofs.Formats.Parser.Encoding.utf16Pull_iff e R b a

/-- On the UTF-8 encoding of a string, the pulled format is the string format. -/
theorem utf8Pull_encode (R : StringParse A) (s : String) (a : A) :
    utf8Pull R (Silmaril.Unicode.utf8 s) a ↔ R s a :=
  Proofs.Formats.Parser.Encoding.utf8Pull_encode R s a

/-- On the UTF-16 encoding of a string, the pulled format is the string format. -/
theorem utf16Pull_encode (e : Silmaril.Formats.Utf16.Endian) (R : StringParse A) (s : String)
    (a : A) : utf16Pull e R (Silmaril.Unicode.utf16 (isBig e) s) a ↔ R s a :=
  Proofs.Formats.Parser.Encoding.utf16Pull_encode e R s a

/-- The UTF-16 pull is the UTF-8 pull reindexed along UTF-16-to-UTF-8 transcoding. -/
theorem utf16Pull_eq_pull_transcode (e : Silmaril.Formats.Utf16.Endian) (R : StringParse A) :
    utf16Pull e R = ParseAST.pull (utf16ToUtf8 e) (utf8Pull R) :=
  Proofs.Formats.Parser.Encoding.utf16Pull_eq_pull_transcode e R

/-- A string format that accepts `"A"` has different UTF-8 and UTF-16 byte formats:
the single byte `41` is UTF-8 for `"A"` and is never UTF-16. -/
theorem utf8Pull_ne_utf16Pull {R : StringParse A} {a : A} (h : R "A" a)
    (e : Silmaril.Formats.Utf16.Endian) : utf8Pull R ≠ utf16Pull e R :=
  Proofs.Formats.Parser.Encoding.utf8Pull_ne_utf16Pull h e

/-! ## Lattice effects -/

theorem utf8Pull_sup (R T : StringParse A) : utf8Pull (R ⊔ T) = utf8Pull R ⊔ utf8Pull T :=
  ParseAST.pull_sup utf8 R T

theorem utf8Pull_iSup {ι : Sort*} (R : ι → StringParse A) :
    utf8Pull (⨆ i, R i) = ⨆ i, utf8Pull (R i) := ParseAST.pull_iSup utf8 R

theorem utf8Pull_inf (R T : StringParse A) : utf8Pull (R ⊓ T) = utf8Pull R ⊓ utf8Pull T :=
  ParseAST.pull_inf_of_functional utf8_functional R T

theorem utf8Pull_iInf {ι : Sort*} [Nonempty ι] (R : ι → StringParse A) :
    utf8Pull (⨅ i, R i) = ⨅ i, utf8Pull (R i) :=
  ParseAST.pull_iInf_of_functional utf8_functional R

/-- `⊤` pulls back to the well-formed UTF-8 byte strings. -/
theorem utf8Pull_top : utf8Pull (⊤ : StringParse A) = fun b _ => ParseAST.accepts utf8 b :=
  ParseAST.pull_top utf8

theorem utf16Pull_sup (e : Silmaril.Formats.Utf16.Endian) (R T : StringParse A) :
    utf16Pull e (R ⊔ T) = utf16Pull e R ⊔ utf16Pull e T := ParseAST.pull_sup _ R T

theorem utf16Pull_inf (e : Silmaril.Formats.Utf16.Endian) (R T : StringParse A) :
    utf16Pull e (R ⊓ T) = utf16Pull e R ⊓ utf16Pull e T :=
  ParseAST.pull_inf_of_functional (utf16_functional e) R T

/-- `⊤` pulls back to the well-formed UTF-16 byte strings in that byte order. -/
theorem utf16Pull_top (e : Silmaril.Formats.Utf16.Endian) :
    utf16Pull e (⊤ : StringParse A) = fun b _ => ParseAST.accepts (utf16 e) b :=
  ParseAST.pull_top _

/-- AST maps commute with the encoding pulls. -/
theorem map_utf8Pull {B : Type v} (f : A → B) (R : StringParse A) :
    ParseAST.map f (utf8Pull R) = utf8Pull (ParseAST.map f R) := ParseAST.map_pull f utf8 R

end Silmaril.Formats.Parser.Encoding
