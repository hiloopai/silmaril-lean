module

public import Silmaril.Formats.Tokenization.Literal.Demo.Thms
public import Silmaril.Formats.SExp.Concrete.Thms
public import Silmaril.Formats.RelativeCST.AnnotatedTreeAdapter
import Silmaril.Proofs.Formats.Tokenization.Literal.Demo.ScanReduction

/-!
# A checked hand-authored English tree

The dictionary recognizes `Birds fly.` in a short ASCII file. Its example
annotation uses Penn Treebank-style labels, with `NNS` for the plural noun
and `VBP` for the non-third-person present verb. The demonstration supplies
the tree shape and labels by hand. The scanner supplies spelling, recognition,
and locations. Trivia remains in the full scan and is omitted from tree leaves.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Literal.Demo.English

open Silmaril.Formats.Ascii.Checked (Text)
open Silmaril.Formats.AnnotatedTree
open Silmaril.Formats.RelativeCST
open Silmaril.Formats.RelativeCST.AnnotatedTreeAdapter
open Silmaril.Formats.SExp (ofList)
open Silmaril.Formats.Tokenization.Literal.Scanner

attribute [local cbv_eval] Proofs.Formats.Tokenization.Literal.Demo.scanBy_nil
  Proofs.Formats.Tokenization.Literal.Demo.scanBy_cons

inductive Word where
  | fly
  deriving DecidableEq, Repr

def entries : List (String × Option Word) :=
  [("Birds", none), ("fly", some .fly), (".", none)]

def dictionary : CharTrie (Option Word) := CharTrie.ofEntries entries

def source : Text := ⟨"Heading\nBirds fly.\n", by decide +kernel⟩

def sentenceStart : Nat := "Heading\n".toUTF8.size

def sentence : Text := Text.ofList (source.toList.drop sentenceStart |>.take 10)

abbrev Leaf := Scanner.Located Char (Option Word)

/-- Sentence offsets start at its byte offset in the original file.
Each scalar of this checked ASCII sentence occupies one byte. -/
def significant : List Leaf :=
  skipWhitespace (locate sentenceStart (scanString dictionary sentence.toString))

def birds : Leaf := ⟨8, 13, ⟨"Birds".toList, .matched none⟩⟩
def fly : Leaf := ⟨14, 17, ⟨"fly".toList, .matched (some .fly)⟩⟩
def period : Leaf := ⟨17, 18, ⟨['.'], .matched none⟩⟩

theorem significant_tokens : significant = [birds, fly, period] := by cbv

theorem emitted_tokens :
    significant.map (fun t => t.token.emit) =
      [.literal "Birds".toList, .mapped .fly, .literal ['.']] := by cbv

abbrev Label := String × Silmaril.Span

def extent (first last : Leaf) : Silmaril.Span :=
  ⟨first.start, last.stop - first.start⟩

def tagged (tag : String) (leaf : Leaf) : NaryTree Label Leaf :=
  .node (tag, extent leaf leaf) [.token leaf]

/-- The shape and tags are hand-authored. The arguments are scanner occurrences. -/
def annotate (noun verb punctuation : Leaf) : NaryTree Label Leaf :=
  .node ("S", extent noun punctuation)
    [.node ("NP", extent noun noun) [tagged "NNS" noun],
     .node ("VP", extent verb verb) [tagged "VBP" verb],
     tagged "." punctuation]

def significantTokens : KTokens Leaf := KTokens.ofList significant

def tree? : Option (NaryTree Label Leaf) :=
  match significantTokens.toList with
  | [noun, verb, punctuation] => some (annotate noun verb punctuation)
  | _ => none

theorem tree?_eq : tree? = some (annotate birds fly period) := by
  rw [tree?, significantTokens, KTokens.toList_ofList, significant_tokens]

def tree : NaryTree Label Leaf := tree?.get (by rw [tree?_eq]; rfl)

theorem tree_eq : tree = annotate birds fly period :=
  Option.get_of_eq_some _ tree?_eq

theorem tree_tokens : tree.tokens = significantTokens.toList := by
  rw [tree_eq, significantTokens, KTokens.toList_ofList, significant_tokens]
  cbv

/-- The one-token window keeps the original position and spelling of the mapped verb. -/
theorem verb_window : (significantTokens.slice 1 1).toList = [fly] := by
  rw [KTokens.toList_slice, significantTokens, KTokens.toList_ofList, significant_tokens]
  rfl

theorem packed_roundtrip : AnnotatedTree.decode tree.flatten = some tree :=
  AnnotatedTree.decode_flatten tree

def cst : RCST Label Leaf :=
  ofSpannedNaryTree ⟨tree, fun _ t => extent t t, fun _ label => label.2⟩

theorem cst_roundtrip : toNaryTree? cst = some tree :=
  ofSpannedNaryTree_toNaryTree? _

def fileSpan (t : Leaf) : FileSpan.FileSpan String := ⟨"birds.txt", extent t t⟩

def sourceBytes : KBytes := KBytes.ofChunks 1 source.toBytes.length (source.toBytes.map UInt8.toNat)

def sliceAt (span : Silmaril.Span) : Option Bytes :=
  (sourceBytes.sliceSpan? span).map KBytes.toList

/-- Every retained tree leaf has its original spelling at its file-relative
position, including the mapped verb. The gap at byte 13 is the space. -/
theorem original_leaf_slices :
    tree.tokens.map (fun t => ((fileSpan t).file, sliceAt (fileSpan t).span)) =
      tree.tokens.map (fun t => ("birds.txt", some t.token.toUtf8.lexeme)) := by cbv

theorem original_sentence_slice :
    (cst.window sourceBytes).map KBytes.toList = some sentence.toBytes := by cbv

/-- Put each label at the head of its S-expression list. Atoms project the
original spelling; the view omits source positions and dictionary payloads. -/
def sexpTree : NaryTree Label Leaf → NaryTree Unit String
  | .token t => .token (String.ofList t.token.lexeme)
  | .node (tag, _) children => .node () (.token tag :: children.map sexpTree)

def sexp : SExp String := SExp.ofNary (sexpTree tree)

theorem sexp_roundtrip : sexp.toNary = sexpTree tree := SExp.toNary_ofNary _

theorem sexp_shape :
    sexp = ofList [.atom "S", ofList [.atom "NP", ofList [.atom "NNS", .atom "Birds"]],
                   ofList [.atom "VP", ofList [.atom "VBP", .atom "fly"]],
                   ofList [.atom ".", .atom "."]] := by
  rw [sexp, tree_eq]
  cbv

theorem sentence_roundtrip : Text.ofBytes? ((byteTokens dictionary sentence).toList.flatMap
    Token.lexeme) = some sentence := by
  rw [byteTokens_lossless, Text.ofBytes?_toBytes]

theorem sentence_utf8 :
    scanBytes dictionary.lower sentence.toBytes = some (byteTokens dictionary sentence).toList :=
  scanBytes_of_text dictionary sentence

/-- On this checked ASCII source, the independent byte scan has the same
file-relative endpoints as the character scan. -/
theorem original_byte_offsets :
    (scanBytes dictionary.lower sentence.toBytes).map (skipWhitespace ∘ locate sentenceStart) =
      some (significant.map (fun t => ⟨t.start, t.stop, t.token.toUtf8⟩)) := by
  rw [sentence_utf8, byteTokens, KTokens.toList_ofList]
  cbv

theorem sentence_triangle : ∃ tokens, Ascii.Commutes sentence tokens ∧
    encodeList Ascii.Token.encode tokens = (byteTokens dictionary sentence).toList.flatMap
      Token.lexeme := by
  obtain ⟨tokens, h⟩ := Ascii.commutes sentence
  exact ⟨tokens, h, (asciiTriangle_sharedBytes dictionary sentence h).symm⟩

/-- `FLY` is a later colliding entry. The canonical earlier `fly` entry wins. -/
def foldedEntries : List (String × Option Word) := entries ++ [("FLY", none)]

theorem default_case_sensitive :
    scanString dictionary "FlY." = [⟨"FlY".toList, .unknown⟩, ⟨['.'], .matched none⟩] := by
  cbv

theorem folded_preserves_spelling :
    skipWhitespace (locate 0 (scanFolded foldedEntries "BIRDS FlY.")) =
      [⟨0, 5, ⟨"BIRDS".toList, .matched none⟩⟩,
       ⟨6, 9, ⟨"FlY".toList, .matched (some .fly)⟩⟩,
       ⟨9, 10, ⟨['.'], .matched none⟩⟩] := by cbv

end Silmaril.Formats.Tokenization.Literal.Demo.English

end
