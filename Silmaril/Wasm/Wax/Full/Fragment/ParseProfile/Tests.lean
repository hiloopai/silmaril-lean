module

import Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Defs
meta import Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Defs
meta import Silmaril.Wasm.Wax.Full.Fragment.Parse.Defs

/-! # Canonical-profile fixtures

Each fixture is a profile token list. It checks membership in the profile, runs both lexers
on the canonical spelling, and compares the token kinds with `PTok.frag`/`PTok.full`. These
are instances of `frag_lex`/`full_lex`. Where the grammar obligation is decidable by running
the parsers, the source-level checker `checkParserAgrees` is also run, as an oracle for the
grammar part, which is not proved here.
-/

namespace Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Tests

meta section

open Silmaril.Wasm.Wax.Full

def w (s : String) : PTok := .word s
def x (s : String) : PTok := .ident s

/-- `fn add ( x : i32 , y : i32 ) -> i32 { x + y ; }` -/
def addFn : List PTok :=
  [w "fn", x "add", w "(", x "x", w ":", x "i32", w ",", x "y", w ":", x "i32", w ")", w "->",
   x "i32", w "{", x "x", w "+", x "y", w ";", w "}"]

/-- A struct type, a labelled loop and comparison operators with sign suffixes. -/
def mixed : List PTok :=
  [w "type", x "point", w "=", w "{", x "x", w ":", w "mut", x "i32", w ",", x "y", w ":",
   x "i64", w "}", w ";", w "fn", x "f", w "(", x "p", w ":", w "&", w "?", x "point", w ")",
   w "{", w "'", x "l", w ":", w "loop", w "{", w "br_if", w "'", x "l", x "p", w ".", x "x",
   w "<s", x "p", w ".", x "x", w ";", w "}", w "}"]

def lexAgrees (ts : List PTok) : Bool :=
  InProfile ts &&
  (match Silmaril.Wasm.Wax.lex (spell ts) with
    | .ok fts => fts.toList.map (·.tok) == ts.map PTok.frag ++ [.eof]
    | .error _ => false) &&
  (match lexString (spell ts) with
    | .ok lts => lts.toList.map (·.tok) == ts.map PTok.full ++ [.eof]
    | .error _ => false)

#guard lexAgrees addFn
#guard lexAgrees mixed
-- Identifiers that extend a keyword, and keywords that prefix longer punctuation.
#guard lexAgrees [x "iff", x "fnx", x "_a", x "a'", w ">>u=", w "/s", w "nan", w "inf"]
-- Outside the profile: a keyword as an identifier, two consecutive quotes, a non-identifier.
#guard !InProfile [x "fn"]
#guard !InProfile [w "'", w "'"]
#guard !InProfile [x "1a"]
-- `' '` really is a character literal for both lexers (why the profile excludes it).
#guard (Silmaril.Wasm.Wax.lex (spell [w "'", w "'"])).toOption.map (·.toList.map (·.tok)) ==
  some [.char ' ', .eof]
-- The grammar oracle on the two canonical programs (not a proof of the grammar obligation).
#guard checkParserAgrees (spell addFn)
#guard checkParserAgrees (spell mixed)

end

end Silmaril.Wasm.Wax.Full.Fragment.ParseProfile.Tests
