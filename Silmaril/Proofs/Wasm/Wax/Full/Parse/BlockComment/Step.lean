module

public import Silmaril.Wasm.Wax.Full.Parse.BlockComment.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment.Scan
import Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment.Rule

namespace Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Parse.Fields
open Silmaril.Wasm.Wax.Full.Parse.BlockComment

variable {src : LexSource} {i : Nat} {part tail rest : List Char}

private theorem opener (h : src.chars.toList.drop i = '/' :: '*' :: rest) :
    Lex.best src.chars i = some (.blockComment,2) ∧ i+2 ≤ src.chars.size ∧
      src.chars.toList.drop (i+2) = rest := by
  have len := congrArg List.length h
  simp at len
  refine ⟨best ?_ ?_, by omega, by rw [← List.drop_drop, h]; rfl⟩
  · simpa using congrArg List.head? h
  · rw [← Array.getElem?_toList, ← List.getElem?_drop, h]; rfl

public theorem step (g : Closes 0 part)
    (h : src.chars.toList.drop i = '/' :: '*' :: (part ++ tail)) :
    Lex.step src i = .ok (none, i+2+part.length) := by
  obtain ⟨win,_,after⟩ := opener h
  simp [Lex.step, win, scan i g after, bind, Except.bind]

public theorem malformed (h : src.chars.toList.drop i = '/' :: '*' :: rest)
    (bad : ¬ ∃ part tail, Closes 0 part ∧ rest = part ++ tail) :
    Lex.step src i = src.err src.chars.size src.chars.size "Malformed comment." := by
  obtain ⟨win,bound,after⟩ := opener h
  have err := (error_iff (d := 0) i bound).mpr (by rw [after]; exact bad)
  simp [Lex.step, win, err, LexSource.err, bind, Except.bind]

/-- Splitting after a prefix preserves every remaining absolute byte offset. -/
private theorem splitOffsets (pre post : List Char) :
    let src := source (pre ++ post)
    let base := (pre.flatMap String.utf8EncodeChar).length
    src.off pre.length = base ∧
      src.offsets.toList.drop pre.length = (indexed base post).map Prod.snd := by
  have drop (n : Nat) : (indexed n (pre ++ post)).drop pre.length =
      indexed (n + (pre.flatMap String.utf8EncodeChar).length) post := by
    induction pre generalizing n with
    | nil => simp
    | cons c pre ih => simp [indexed, ih, Nat.add_assoc]
  dsimp only
  have suffix : (source (pre ++ post)).offsets.toList.drop pre.length =
      (indexed (pre.flatMap String.utf8EncodeChar).length post).map Prod.snd := by
    simp [source, ← List.map_drop, drop]
  refine ⟨?_,suffix⟩
  unfold LexSource.off
  rw [← Array.getElem?_toList, ← List.head?_drop, suffix]
  cases post <;> simp [source, indexed]

public theorem located (pre tail : List Char) (g : Closes 0 part) :
    let src := source (pre ++ '/' :: '*' :: (part ++ tail))
    let j := pre.length + 2 + part.length
    let start := (pre.flatMap String.utf8EncodeChar).length
    let stop := start + 2 + (part.flatMap String.utf8EncodeChar).length
    Lex.step src pre.length = .ok (none, j) ∧ src.loc pre.length j = ⟨start, stop⟩ ∧
      src.chars.toList.drop j = tail ∧ src.offsets.toList.drop j = (indexed stop tail).map Prod.snd := by
  dsimp only
  have stop := splitOffsets (pre ++ '/' :: '*' :: part) tail
  have start := (splitOffsets pre ('/' :: '*' :: (part ++ tail))).1
  refine ⟨step (tail := tail) g (by simp [source]), ?_, by simp [source, ← List.drop_drop], ?_⟩
  · unfold LexSource.loc
    rw [start]
    congr 1
    simpa [List.append_assoc, show '/'.utf8Size = 1 by decide, show '*'.utf8Size = 1 by decide,
      Nat.add_comm, Nat.add_left_comm] using stop.1
  · simpa [List.append_assoc, show '/'.utf8Size = 1 by decide, show '*'.utf8Size = 1 by decide,
      Nat.add_comm, Nat.add_left_comm] using stop.2

end Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment
