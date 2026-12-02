module

public import Silmaril.Formats.Compression.Lz4Frame.Linked.Defs
import Silmaril.Formats.Compression.Lz4Raw.History.Thms

public section

namespace Silmaril.Formats.Compression.Lz4Frame.Linked

open Silmaril.Formats.Compression.Lz4Frame

theorem history_step (history block : List UInt8) :
    (Lz4Raw.History.advance history block).length ≤ Lz4Raw.History.limit :=
  Lz4Raw.History.advance_length_le history block

/- The successful block list is exactly the ordered history-threaded expansion
  used by the public decoder, and its pieces consume the caller's output room. -/
private theorem bind_ok {ε α β : Type} {input : Except ε α} {next : α → Except ε β} {out : β}
    (success : (input >>= next) = .ok out) : ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, success⟩

def Ordered (history : List UInt8) (room : Nat) :
    List Block → List (List UInt8) → Prop
  | [], [] => room = 0
  | block :: blocks, piece :: pieces =>
      decodeBlock history room block = .ok piece ∧
        Ordered (Lz4Raw.History.advance history piece) (room - piece.length) blocks pieces
  | _, _ => False

theorem decodeBlocks_ordered {history : List UInt8} {room : Nat} {blocks : List Block}
    {pieces : List (List UInt8)}
    (success : decodeBlocks history room blocks = .ok pieces) :
    Ordered history room blocks pieces ∧ pieces.flatten.length = room := by
  induction blocks generalizing history room pieces with
  | nil =>
    simp only [decodeBlocks] at success
    split at success
    · rename_i empty
      cases Except.ok.inj success
      exact ⟨by simp [Ordered, empty], by simp [empty]⟩
    · contradiction
  | cons block blocks ih =>
    simp only [decodeBlocks] at success
    obtain ⟨piece, first, success⟩ := bind_ok success
    simp only [decodeBlock] at first
    split at success
    · rename_i fits
      obtain ⟨pieces, later, success⟩ := bind_ok success
      cases Except.ok.inj success
      obtain ⟨ordered, length⟩ := ih (history := Lz4Raw.History.advance history piece)
        (room := room - piece.length) later
      refine ⟨?_, ?_⟩
      · exact ⟨first, ordered⟩
      · rw [List.flatten_cons, List.length_append, length]
        omega
    · contradiction


end Silmaril.Formats.Compression.Lz4Frame.Linked
