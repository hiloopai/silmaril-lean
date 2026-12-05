module

public import Silmaril.Formats.Tokenization.BPE.Vocabulary.Defs
import Silmaril.Formats.Tokenization.BPE.Thms
import all Silmaril.Formats.Tokenization.BPE.Defs
import Silmaril.Formats.Tokenization.Vocabulary.Parse.Thms

public section

namespace Silmaril.Proofs.Formats.Tokenization.BPE.Vocabulary

open Silmaril.Formats.Tokenization
open Silmaril.Formats.Tokenization.BPE
open Silmaril.Formats.Tokenization.Vocabulary
open Silmaril.Formats.Tokenization.Literal

variable (v : RankedVocabulary)

theorem rankLookup_toNat (bytes : Bytes) :
    (v.rankLookup bytes).map UInt32.toNat = v.vocab.lookupNat? .ordinary bytes := by
  cases h : v.vocab.lookup? .ordinary bytes with
  | none => simp [RankedVocabulary.rankLookup, Compiled.lookupNat?, h]
  | some id =>
    have hit : v.vocab.lookupNat? .ordinary bytes = some id.erase := by
      simp [Compiled.lookupNat?, h]
    have row := Compiled.lookupNat?_rows_iff.mp hit
    have entry : (bytes, id.erase) ∈ spellingEntries v.vocab.catalog.rows .ordinary :=
      List.mem_filterMap.mpr ⟨_, row, by simp [Row.spelling?]⟩
    have bound : id.erase < UInt32.size := by
      simpa using List.all_eq_true.mp v.bounded _ entry
    simp [RankedVocabulary.rankLookup, h, hit, Nat.mod_eq_of_lt bound]

private theorem mergeAt_positive {chunks : List Bytes} {i : Nat}
    {next : {next : List Bytes // next.length < chunks.length}}
    (step : mergeAt? chunks i = some next) (positive : ∀ b ∈ chunks, b ≠ []) :
    ∀ b ∈ next.val, b ≠ [] := by
  induction chunks generalizing i with
  | nil => simp [mergeAt?] at step
  | cons head tail ih =>
    cases i with
    | zero =>
      cases tail with
      | nil => simp [mergeAt?] at step
      | cons right rest =>
        simp only [mergeAt?, Option.some.injEq] at step
        subst next
        intro b mem
        rcases List.mem_cons.mp mem with rfl | inRest
        · exact fun h => positive head (by simp) (List.append_eq_nil_iff.mp h).1
        · exact positive b (by simp [inRest])
    | succ i =>
      cases h : mergeAt? tail i with
      | none => simp [mergeAt?, h] at step
      | some rest =>
        simp only [mergeAt?, h, Option.map_some, Option.some.injEq] at step
        subst next
        intro b mem
        rcases List.mem_cons.mp mem with rfl | inRest
        · exact positive b (by simp)
        · exact ih h (fun c m => positive c (List.mem_cons_of_mem _ m)) b inRest

private theorem mergeAll_positive (ranks : RankLookup) (chunks : List Bytes)
    (positive : ∀ b ∈ chunks, b ≠ []) : ∀ b ∈ mergeAll ranks chunks, b ≠ [] := by
  induction chunks using mergeAll.induct ranks with
  | case1 chunks h => simpa only [mergeAll, h] using positive
  | case2 chunks next h ih =>
    rw [mergeAll, h]
    obtain ⟨m, _, step⟩ := Option.bind_eq_some_iff.mp h
    exact ih (mergeAt_positive step positive)

private theorem chunks_positive (input : Bytes) : ∀ b ∈ v.chunks input, b ≠ [] := by
  cases input with
  | nil => simp [RankedVocabulary.chunks]
  | cons head tail =>
    cases hit : v.rankLookup (head :: tail) with
    | some rank => simp [RankedVocabulary.chunks, hit]
    | none =>
      simpa [RankedVocabulary.chunks, hit, segment] using
        mergeAll_positive v.rankLookup ((head :: tail).map fun b => [b]) (by simp)

private theorem chunks_flatten (input : Bytes) : (v.chunks input).flatten = input := by
  cases input with
  | nil => rfl
  | cons head tail =>
    cases hit : v.rankLookup (head :: tail) <;>
      simp [RankedVocabulary.chunks, hit, segment_flatten]

private theorem mapM_project {input : List Bytes} :
    ((input.mapM fun bytes =>
        (v.vocab.lookup? .ordinary bytes).map fun id => (⟨id, bytes⟩ : Piece v.vocab.Id))).map
      (List.map fun p => p.id.erase.toUInt32) = input.mapM v.rankLookup := by
  induction input with
  | nil => rfl
  | cons byte rest ih =>
    cases hit : v.vocab.lookup? .ordinary byte <;>
      simp [List.mapM_cons, RankedVocabulary.rankLookup, hit, ← ih, Function.comp_def,
        Option.bind_map]

theorem encodePieces_ranks (input : Bytes) :
    (v.encodePieces? input).map (List.map fun p => p.id.erase.toUInt32) =
      encodePiece? v.rankLookup input := by
  rw [RankedVocabulary.encodePieces?, mapM_project]
  cases input with
  | nil => rfl
  | cons head tail =>
    cases hit : v.rankLookup (head :: tail) <;>
      simp [RankedVocabulary.chunks, encodePiece?, encodeMerges?, hit, List.mapM_cons]

private theorem mapM_valid {input : List Bytes} {pieces : List (Piece v.vocab.Id)}
    (h : (input.mapM fun bytes =>
        (v.vocab.lookup? .ordinary bytes).map fun id => (⟨id, bytes⟩ : Piece v.vocab.Id)) =
      some pieces) :
    pieces.map Piece.bytes = input ∧
      ∀ p ∈ pieces, v.vocab.lookup? .ordinary p.bytes = some p.id := by
  induction input generalizing pieces with
  | nil =>
    cases h
    simp
  | cons bytes rest ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨p, head, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨id, hit, rfl⟩ := Option.map_eq_some_iff.mp head
    obtain ⟨ps, mapped, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨agrees, found⟩ := ih mapped
    simpa [agrees, hit] using found

theorem encodePieces_parse {input : Bytes} {pieces : List (Piece v.vocab.Id)}
    (h : v.encodePieces? input = some pieces) : v.vocab.Parse pieces input := by
  obtain ⟨bytes, hit⟩ := mapM_valid v h
  refine Compiled.parse_iff.mpr ⟨?_, ?_⟩
  · intro p mem
    have inChunks : p.bytes ∈ v.chunks input := bytes ▸ List.mem_map_of_mem (f := Piece.bytes) mem
    exact ⟨chunks_positive v input p.bytes inChunks, Compiled.lookup?_eq_some_iff.mp (hit p mem)⟩
  · rw [List.flatMap_def, bytes, chunks_flatten]

theorem encodePieces_decode {input : Bytes} {pieces : List (Piece v.vocab.Id)}
    (h : v.encodePieces? input = some pieces) :
    (pieces.mapM fun p => v.vocab.decode? .ordinary p.id).map List.flatten = some input := by
  obtain ⟨denotes, bytes⟩ := Compiled.parse_iff.mp (encodePieces_parse v h)
  have decode : (pieces.mapM fun p => v.vocab.decode? .ordinary p.id) =
      some (pieces.map Piece.bytes) := by
    clear h bytes
    induction pieces with
    | nil => rfl
    | cons p rest ih =>
      have head := (denotes p (by simp)).2
      have tail := ih (fun q mem => denotes q (List.mem_cons_of_mem _ mem))
      simp [List.mapM_cons, Compiled.family] at head ⊢
      simp [head, tail]
  rw [decode, Option.map_some, ← List.flatMap_def, bytes]

theorem encodePieces_total {input : Bytes}
    (covered : ∀ byte ∈ input, ∃ id, v.vocab.lookup? .ordinary [byte] = some id) :
    ∃ pieces, v.encodePieces? input = some pieces := by
  obtain ⟨ranks, result⟩ := encodePiece?_total (ranks := v.rankLookup) (piece := input) (by
    intro byte mem
    obtain ⟨id, hit⟩ := covered byte mem
    exact ⟨id.erase.toUInt32, by simp [RankedVocabulary.rankLookup, hit]⟩)
  have agrees := encodePieces_ranks v input
  rw [result] at agrees
  exact (Option.map_eq_some_iff.mp agrees).imp fun _ h => h.1

theorem encodePieces_total_iff {input : Bytes} :
    (∃ pieces, v.encodePieces? input = some pieces) ↔ v.ValidPiece input := by
  constructor
  · rintro ⟨pieces, encoded⟩ chunk mem
    obtain ⟨bytes, hit⟩ := mapM_valid v encoded
    obtain ⟨p, inPieces, rfl⟩ := List.mem_map.mp (bytes.symm ▸ mem)
    exact ⟨p.id, hit p inPieces⟩
  · unfold RankedVocabulary.encodePieces? RankedVocabulary.ValidPiece
    generalize v.chunks input = chunks
    induction chunks with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons bytes rest ih =>
      intro valid
      obtain ⟨id, hit⟩ := valid bytes (by simp)
      obtain ⟨ps, found⟩ := ih (fun chunk mem => valid chunk (List.mem_cons_of_mem _ mem))
      exact ⟨⟨id, bytes⟩ :: ps, by simp [List.mapM_cons, hit, found]⟩

theorem contiguous {Id : Type} (start : Nat) (pieces : List (Piece Id)) :
    (locate start pieces).map Scanner.Located.start ++ [start + (pieces.flatMap Piece.bytes).length] =
      start :: (locate start pieces).map Scanner.Located.stop := by
  induction pieces generalizing start with
  | nil => simp [locate, Scanner.locate]
  | cons head tail ih =>
    simpa [locate, Piece.toToken, Scanner.locate, List.flatMap_cons, Nat.add_assoc] using
      congrArg (start :: ·) (ih (start + head.bytes.length))

theorem encodeSpans_sound {start : Nat} {input : Bytes}
    {spans : List (Scanner.Located UInt8 v.vocab.Id)}
    (h : v.encodeSpans? start input = some spans) :
    (∃ pieces, v.vocab.Parse pieces input ∧ spans = locate start pieces) ∧
      spans.map Scanner.Located.start ++ [start + input.length] =
        start :: spans.map Scanner.Located.stop := by
  obtain ⟨pieces, encoded, rfl⟩ := Option.map_eq_some_iff.mp h
  have parsed := encodePieces_parse v encoded
  exact ⟨⟨pieces, parsed, rfl⟩, (Compiled.parse_iff.mp parsed).2 ▸ contiguous start pieces⟩

theorem parse_map_lookup {small loaded : Compiled} (f : small.Id → loaded.Id)
    (lookup : ∀ ⦃bytes id⦄, small.lookup? .ordinary bytes = some id →
      loaded.lookup? .ordinary bytes = some (f id))
    {pieces : List (Piece small.Id)} {input : Bytes} (parsed : small.Parse pieces input) :
    loaded.Parse (pieces.map (Piece.map f)) input := by
  obtain ⟨denotes, bytes⟩ := Compiled.parse_iff.mp parsed
  refine Compiled.parse_iff.mpr ⟨?_, by simpa [List.flatMap_map, Function.comp_def, Piece.map]⟩
  intro p mem
  obtain ⟨source, inPieces, rfl⟩ := List.mem_map.mp mem
  obtain ⟨pos, denotes⟩ := denotes source inPieces
  exact ⟨pos, Compiled.lookup?_eq_some_iff.mp (lookup (Compiled.lookup?_eq_some_iff.mpr denotes))⟩

end Silmaril.Proofs.Formats.Tokenization.BPE.Vocabulary
