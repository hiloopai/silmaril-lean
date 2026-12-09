module

public import Silmaril.Formats.Multipart.Jsonl.Concordance.Defs
import Silmaril.Proofs.Formats.Multipart.Jsonl.Concordance

@[expose] public section
namespace Silmaril.Formats.Multipart.Jsonl

theorem Covers.append {start mid stop : Nat} {s t p q : List UInt8}
    (left : Covers start mid s p) (right : Covers mid stop t q) :
    Covers start stop (s ++ t) (p ++ q) :=
  Proofs.Formats.Multipart.Jsonl.coversAppend left right

theorem lengthAppend {α : Type} {s t : List α} {m n : Nat}
    (left : s.length = m) (right : t.length = n) :
    (s ++ t).length = m + n := by rw [List.length_append, left, right]

open Silmaril.Formats.JsonLines.Records (blank)

theorem prefixRow {item start len : Nat} {text : List UInt8} {value : JsonWire.Ast}
    (size : text.length = len) (noLf : (10 : UInt8) ∉ text) (nonblank : blank text = false)
    (decoded : JsonWire.parse? (Bytes.ofList text) = some value) :
    Prefix item start (item + 1) (start + len + 1) (text ++ [10])
      [⟨⟨item⟩, ⟨⟨start⟩, len⟩, true, value⟩] :=
  Proofs.Formats.Multipart.Jsonl.prefixRow size noLf nonblank decoded

theorem finalRow {item start len : Nat} {text : List UInt8} {value : JsonWire.Ast}
    (size : text.length = len) (noLf : (10 : UInt8) ∉ text) (nonblank : blank text = false)
    (decoded : JsonWire.parse? (Bytes.ofList text) = some value) :
    parse ⟨item⟩ ⟨start⟩ text = .ok [⟨⟨item⟩, ⟨⟨start⟩, len⟩, false, value⟩] :=
  Proofs.Formats.Multipart.Jsonl.finalRow size noLf nonblank decoded

theorem Prefix.append {i j k a b c : Nat} {s t : List UInt8} {p q : List Record}
    (left : Prefix i a j b s p) (right : Prefix j b k c t q) :
    Prefix i a k c (s ++ t) (p ++ q) :=
  Proofs.Formats.Multipart.Jsonl.prefixAppend left right

theorem Prefix.finish {i j a b : Nat} {s t : List UInt8} {p q : List Record}
    (left : Prefix i a j b s p) (right : parse ⟨j⟩ ⟨b⟩ t = .ok q) :
    parse ⟨i⟩ ⟨a⟩ (s ++ t) = .ok (p ++ q) :=
  Proofs.Formats.Multipart.Jsonl.prefixFinish left right

theorem Prefix.atEof {i j a b : Nat} {wire : List UInt8} {records : List Record}
    (h : Prefix i a j b wire records) : parse ⟨i⟩ ⟨a⟩ wire = .ok records :=
  Proofs.Formats.Multipart.Jsonl.prefixAtEof h

end Silmaril.Formats.Multipart.Jsonl
