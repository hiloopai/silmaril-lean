module

import all Init.Data.Array.BinSearch
meta import Lean.Elab.Tactic.Cbv
import all Silmaril.Languages.Rust.Frontend.Items
import all Silmaril.Languages.Rust.Grammar.Attribute
import all Silmaril.Languages.Rust.Grammar.Defs
import all Silmaril.Languages.Rust.Grammar.Items
import all Silmaril.Languages.Rust.Grammar.ItemSequence
import all Silmaril.Languages.Rust.Grammar.ModuleBody.Defs
import all Silmaril.Languages.Rust.Grammar.Parser
import all Silmaril.Languages.Rust.Grammar.SimplePath
import all Silmaril.Languages.Rust.Grammar.Visibility.Defs
import all Silmaril.Languages.Rust.Token.Group
import all Silmaril.Languages.Rust.Token.Lex
import all Silmaril.Languages.Rust.Token.UnicodeXid
meta import Silmaril.Languages.Rust.Frontend.Items

/-! # Use-tree AST, prefix, and diagnostic regressions from source -/

namespace Silmaril.Languages.Rust.Frontend

private def segmentPath (start stop : Nat) (spelling : String) : SimplePath :=
  ⟨⟨start, stop⟩, none, ⟨⟨start, stop⟩, spelling⟩, []⟩

private def nestedTree : UseTree :=
  .group (some (.path ⟨⟨8, 21⟩, some ⟨8, 10⟩, ⟨⟨10, 18⟩, "r#東京"⟩,
    [⟨⟨18, 20⟩, ⟨⟨20, 21⟩, "p"⟩⟩]⟩ ⟨21, 23⟩)) ⟨23, 24⟩ ⟨79, 80⟩
    [(.simple (segmentPath 24 28 "self") (some ⟨⟨29, 31⟩, .ident ⟨⟨32, 38⟩, "type", true⟩⟩),
        some ⟨38, 39⟩),
     (.group (some (.path (segmentPath 40 41 "q") ⟨41, 43⟩)) ⟨43, 44⟩ ⟨55, 56⟩
        [(.simple (segmentPath 44 46 "β") (some ⟨⟨47, 49⟩, .underscore ⟨50, 51⟩⟩), some ⟨51, 52⟩),
         (.glob none ⟨53, 54⟩, some ⟨54, 55⟩)], some ⟨56, 57⟩),
     (.group (some (.path (segmentPath 58 63 "empty") ⟨63, 65⟩)) ⟨65, 66⟩ ⟨66, 67⟩ [],
        some ⟨67, 68⟩),
     (.group (some (.root ⟨69, 71⟩)) ⟨71, 72⟩ ⟨72, 73⟩ [], some ⟨73, 74⟩),
     (.glob (some (.root ⟨75, 77⟩)) ⟨77, 78⟩, some ⟨78, 79⟩)]

set_option maxRecDepth 4096 in
example : parseItemFile
    "pub use ::r#東京::p::{self as r#type, q::{β as _, *,}, empty::{}, ::{}, ::*,};\n" =
    .ok ⟨⟨0, 82⟩, [], [⟨⟨[], some (.pub ⟨0, 3⟩)⟩,
      .useTreeItem ⟨⟨4, 81⟩, ⟨4, 7⟩, nestedTree, ⟨80, 81⟩⟩⟩]⟩ := by cbv

example : nestedTree.span = ⟨8, 80⟩ := by cbv

example : parseItemFile "use *; use ::*; use p::*; use {}; use ::{};" = .ok
    ⟨⟨0, 43⟩, [],
      [⟨⟨[], none⟩, .useTreeItem ⟨⟨0, 6⟩, ⟨0, 3⟩, .glob none ⟨4, 5⟩, ⟨5, 6⟩⟩⟩,
       ⟨⟨[], none⟩, .useTreeItem ⟨⟨7, 15⟩, ⟨7, 10⟩,
         .glob (some (.root ⟨11, 13⟩)) ⟨13, 14⟩, ⟨14, 15⟩⟩⟩,
       ⟨⟨[], none⟩, .useTreeItem ⟨⟨16, 25⟩, ⟨16, 19⟩,
         .glob (some (.path (segmentPath 20 21 "p") ⟨21, 23⟩)) ⟨23, 24⟩, ⟨24, 25⟩⟩⟩,
       ⟨⟨[], none⟩, .useTreeItem ⟨⟨26, 33⟩, ⟨26, 29⟩,
         .group none ⟨30, 31⟩ ⟨31, 32⟩ [], ⟨32, 33⟩⟩⟩,
       ⟨⟨[], none⟩, .useTreeItem ⟨⟨34, 43⟩, ⟨34, 37⟩,
         .group (some (.root ⟨38, 40⟩)) ⟨40, 41⟩ ⟨41, 42⟩ [], ⟨42, 43⟩⟩⟩]⟩ := by cbv

example : parseItemFile "mod m { use ::{std::fmt, {self}}; }" = .ok
    ⟨⟨0, 35⟩, [], [⟨⟨[], none⟩, .modItem ⟨⟨0, 35⟩, ⟨0, 3⟩, ⟨⟨4, 5⟩, "m", false⟩,
      .inline ⟨6, 7⟩ ⟨34, 35⟩ [] [⟨⟨[], none⟩, .useTreeItem ⟨⟨8, 33⟩, ⟨8, 11⟩,
        .group (some (.root ⟨12, 14⟩)) ⟨14, 15⟩ ⟨31, 32⟩
          [(.simple ⟨⟨15, 23⟩, none, ⟨⟨15, 18⟩, "std"⟩, [⟨⟨18, 20⟩, ⟨⟨20, 23⟩, "fmt"⟩⟩]⟩
              none, some ⟨23, 24⟩),
           (.group none ⟨25, 26⟩ ⟨30, 31⟩ [(.simple (segmentPath 26 30 "self") none, none)], none)],
          ⟨32, 33⟩⟩⟩]⟩⟩]⟩ := by cbv

private def itemPrefix (source : String) : Except Diagnostic (Decorated Item × List TokenTree) := do
  let stream ← (lex source).bind group
  Grammar.parseItemPrefix stream.eofByte stream.trees

set_option maxRecDepth 4096 in
example : itemPrefix "use λ::{super, crate::r#gen}; struct S; ;" = .ok
    (⟨⟨[], none⟩, .useTreeItem ⟨⟨0, 30⟩, ⟨0, 3⟩,
      .group (some (.path (segmentPath 4 6 "λ") ⟨6, 8⟩)) ⟨8, 9⟩ ⟨28, 29⟩
        [(.simple (segmentPath 9 14 "super") none, some ⟨14, 15⟩),
         (.simple ⟨⟨16, 28⟩, none, ⟨⟨16, 21⟩, "crate"⟩,
           [⟨⟨21, 23⟩, ⟨⟨23, 28⟩, "r#gen"⟩⟩]⟩ none, none)], ⟨29, 30⟩⟩⟩,
      [.leaf ⟨31, 37⟩ (.word "struct"), .leaf ⟨38, 39⟩ (.word "S"),
       .leaf ⟨39, 40⟩ (.punct ';' .alone), .leaf ⟨41, 42⟩ (.punct ';' .alone)]) := by cbv

private def issue (source : String) : Option (Phase × ErrorCode × Span × Option Span × String) :=
  match parseItemFile source with
  | .ok _ => none
  | .error d => some (d.phase, d.code, d.span, d.relatedSpan, d.message)

private def expected (start stop : Nat) (what : String) :
    Option (Phase × ErrorCode × Span × Option Span × String) :=
  some (.parse, .expected, ⟨start, stop⟩, none, "expected " ++ what)

#guard issue "use λ::{α β};" = expected 12 14 ", or end of use group"
#guard issue "use λ::{α,,};" = expected 12 13 "import path segment"
#guard issue "use λ::{,};" = expected 9 10 "import path segment"
#guard issue "use λ: :{α};" = expected 6 7 ";"
#guard issue "use λ:/* gap */:{α};" = expected 6 7 ";"
#guard issue "use λ::{α::};" = expected 13 13 "import path segment"
#guard issue "use λ::{α::,};" = expected 13 14 "import path segment"
#guard issue "use λ::{α::::{β}};" = expected 13 14 "import path segment"
#guard issue "use λ::{α::[β]};" = expected 13 17 "import path segment"
#guard issue "use λ::{α::<β>};" = expected 13 14 "import path segment"
#guard issue "use λ::{α::gen};" = expected 13 16 "import path segment"
#guard issue "use λ::{α::Self};" = expected 13 17 "import path segment"
#guard issue "use λ::{α as};" = expected 14 14 "identifier"
#guard issue "use λ::{α as self};" = expected 15 19 "identifier"
#guard issue "use λ::{α as r#self};" =
    some (.lex, .invalidLexeme, ⟨15, 21⟩, none, "invalid raw identifier")
#guard issue "use λ::{α} as _;" = expected 13 15 ";"
#guard issue "use λ::* as α;" = expected 10 12 ";"
#guard issue "use λ::{α::* as _};" = expected 15 17 ", or end of use group"
#guard issue "use λ::{α::{} as a};" = expected 16 18 ", or end of use group"
#guard issue "use λ::{α}  " = expected 14 14 ";"
#guard issue "use λ::{α} use β;" = expected 13 16 ";"
#guard issue "use λ::{α];" =
    some (.group, .mismatchedClose, ⟨11, 12⟩, some ⟨8, 9⟩, "mismatched closing delimiter")

end Silmaril.Languages.Rust.Frontend
