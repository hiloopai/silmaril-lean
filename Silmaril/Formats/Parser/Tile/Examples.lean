module

import Silmaril.Formats.Parser.Tile.Thms

/-! # Kernel-checked assembly examples: raw, identity-bytes and a toy typed kind -/

namespace Silmaril.Formats.Parser.Tile.Examples

open Silmaril.Formats.Parser Silmaril.Formats.Parser.Tile
open Silmaril.Formats.Tokenization (Bytes)
open Silmaril.Semantics.WebTiles

/-- Whether an entry is typed. -/
def isTyped {A : Type} : SubresourceAst A → Bool
  | .raw _ => false
  | .typed _ => true

/-- The error, or each path with whether it is typed. -/
def outcome {P : Profile} : Except AssemblyError (Manifest P) → AssemblyError ⊕ List (String × Bool)
  | .error e => .inl e
  | .ok tile => .inr (tile.resources.map fun entry => (entry.1, isTyped entry.2))

/-- A toy kind: seven-bit text, whose AST is its length. Other bytes are rejected. -/
def asciiExec : ExecProfile where
  Kind := Unit
  Ast _ := Nat
  parse _ bytes := if bytes.all (· < 128) then some bytes.length else none
  classify mediaType _ := if mediaType == some "text/plain" then some () else none

def input : TileInput Nat :=
  { name := "demo"
    declared :=
      [ { path := "/", ref := 0, mediaType := some "text/plain" }
      , { path := "/blob", ref := 1, mediaType := none
          metadata := [("content-language", "en")] } ] }

def resolveGood : Resolver Nat
  | 0 => some [0x68, 0x69]
  | 1 => some [0xFF]
  | _ => none

def resolveBadText : Resolver Nat
  | 0 => some [0xC3, 0xA9]
  | 1 => some [0xFF]
  | _ => none

def resolveMissing : Resolver Nat
  | 0 => some [0x68, 0x69]
  | _ => none

/-! ## Typed path -/

example : outcome (assemble? asciiExec resolveGood input) =
    .inr [("/", true), ("/blob", false)] := by decide

example : (assemble? asciiExec resolveGood input).toOption.map
    (fun tile => tile.resources.map fun entry => (match entry.2 with
      | .typed ⟨(), n⟩ => n
      | .raw bytes => bytes.length + 100 : Nat)) = some [2, 101] := by decide

/-! ## Parse failure: strict rejects, rawFallback keeps the raw bytes -/

example : outcome (assemble? asciiExec resolveBadText input) =
    .inl (.parseFailed "/") := by decide

example : outcome (assembleWith? asciiExec .rawFallback resolveBadText input) =
    .inr [("/", false), ("/blob", false)] := by decide

/-! ## Missing data and a missing root -/

example : outcome (assembleWith? asciiExec .rawFallback resolveMissing input) =
    .inl (.missingData "/blob") := by decide

example : (assemble? asciiExec resolveMissing input).toOption = none :=
  assembleWith?_missing asciiExec .strict resolveMissing (d := input.declared[1]) (by decide) rfl

/-- The default assembly is strict; the bad text is rejected by `assemble?_strict_reject`. -/
example : (assemble? asciiExec resolveBadText input).toOption = none :=
  assemble?_strict_reject asciiExec resolveBadText (d := input.declared[0]) (bytes := [0xC3, 0xA9])
    (k := ()) (by decide) rfl rfl rfl

example : outcome (assembleWith? asciiExec .rawFallback resolveGood { input with
    declared := input.declared.drop 1 }) = .inl .missingRoot := by decide

/-! ## Raw and identity-bytes instantiations -/

example : outcome (assemble? rawExec resolveBadText input) =
    .inr [("/", false), ("/blob", false)] := by decide

example : (assemble? bytesExec resolveGood input).toOption.map
    (fun tile => tile.resources.map fun entry => (match entry.2 with
      | .typed ⟨(), bytes⟩ => bytes
      | .raw _ => [] : Bytes)) = some [[0x68, 0x69], [0xFF]] := by decide

/-- Raw-fallback assembly cannot fail once everything resolves and `/` is declared. -/
example : ∃ tile, assembleWith? asciiExec .rawFallback resolveBadText input = .ok tile :=
  assembleWith?_rawFallback_ok asciiExec resolveBadText
    (by intro d hd; simp [input] at hd; rcases hd with rfl | rfl <;> rfl)
    ⟨_, List.mem_cons_self, rfl⟩

/-! ## Declarations and metadata stay beside the assembled entries -/

example : (assemble? asciiExec resolveGood input).toOption.map
    (fun tile => (annotate input tile).map fun x => (x.1.path, x.1.metadata, isTyped x.2)) =
    some [("/", [], true), ("/blob", [("content-language", "en")], false)] := by decide

end Silmaril.Formats.Parser.Tile.Examples
