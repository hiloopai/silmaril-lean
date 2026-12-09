module

public import Silmaril.Formats.Compression.Zstd.SequenceTables.Defs
import Silmaril.Formats.Compression.Zstd.FseTable.Thms
import Silmaril.Formats.Compression.Zstd.FseTable.NCount.Thms
import Init.Omega

public section

/-! The sequence-section prefix (count, modes, three table descriptions and
the reverse-stream boundary) is determined by its bytes. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Unique

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.SequenceTables
open FseTable (Alphabet)

theorem append_split {α : Type} {a a' b b' : List α} (same : a ++ b = a' ++ b')
    (length : a.length = a'.length) : a = a' ∧ b = b' :=
  List.append_inj same length

/-- The sequence count's one-, two- or three-byte encoding is fixed by its
first byte, so it is a determined prefix. -/
theorem count_unique {encoded encoded' rest rest' : List UInt8} {count count' : Nat}
    (wire : LiteralBlock.SequenceCountWire encoded count)
    (wire' : LiteralBlock.SequenceCountWire encoded' count')
    (same : encoded ++ rest = encoded' ++ rest') :
    encoded = encoded' ∧ count = count' ∧ rest = rest' := by
  cases wire <;> cases wire' <;> simp only [List.cons_append, List.nil_append, List.cons.injEq]
    at same <;> first
    | (obtain ⟨rfl, rfl⟩ := same; exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨rfl, rfl, rfl⟩ := same; exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨rfl, rfl, rfl, rfl⟩ := same; exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨rfl, -⟩ := same; omega)
    | (obtain ⟨h, -⟩ := same; subst h; simp_all)
    | (obtain ⟨-, rfl, rfl, rfl⟩ := same; exact ⟨rfl, rfl, rfl⟩)

/-- One table description, in a given mode, is a determined prefix of its
bytes, and it determines the table. -/
theorem tableWire_unique {alphabet : Alphabet} {mode : Nat} {used used' rest rest' : List UInt8}
    {table table' : Table} (wire : TableWire alphabet mode used rest table)
    (wire' : TableWire alphabet mode used' rest' table') (same : used ++ rest = used' ++ rest') :
    used = used' ∧ rest = rest' ∧ table = table' := by
  cases wire with
  | predefined _ fse _ =>
    cases wire' with
    | predefined _ fse' _ =>
      simp only [List.nil_append] at same
      exact ⟨rfl, same, by rw [FseTable.TableWire.unique fse fse']⟩
  | rle _ =>
    cases wire' with
    | rle _ =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨rfl, rfl, rfl⟩
  | transmitted restEq bytes valid fse _ =>
    cases wire' with
    | transmitted restEq' bytes' valid' fse' _ =>
      rw [same] at valid
      have parsed := FseTable.NCount.Prefix.Valid.unique valid valid'
      subst parsed
      have rests : rest = rest' := restEq.symm.trans restEq'
      subst rests
      obtain ⟨rfl, -⟩ := append_split same (bytes.symm.trans bytes')
      exact ⟨rfl, rfl, by rw [FseTable.TableWire.unique fse fse']⟩

/-- A table relation whose descriptions are determined prefixes. -/
abbrev Determinate (relation : TableRelation) : Prop :=
  ∀ alphabet mode used used' rest rest' table table',
    relation alphabet mode used rest table → relation alphabet mode used' rest' table' →
    used ++ rest = used' ++ rest' → used = used' ∧ rest = rest' ∧ table = table'

theorem tableWire_determinate : Determinate TableWire :=
  fun _ _ _ _ _ _ _ _ wire wire' same => tableWire_unique wire wire' same

theorem layout_cases {relation : TableRelation} {input : List UInt8} {result : Section}
    (wire : SectionLayout relation input result) :
    (LiteralBlock.SequenceCountWire input 0 ∧ result = .empty) ∨
      ∃ encoded ll ofc ml stream mode count tables,
        LiteralBlock.SequenceCountWire encoded count ∧ 0 < count ∧
        relation .literalLength (literalMode mode) ll (ofc ++ ml ++ stream) tables.literalLength ∧
        relation .offset (offsetMode mode) ofc (ml ++ stream) tables.offset ∧
        relation .matchLength (matchMode mode) ml stream tables.matchLength ∧
        input = encoded ++ (mode :: (ll ++ (ofc ++ (ml ++ stream)))) ∧
        result = .coded count tables stream := by
  cases wire with
  | empty count => exact .inl ⟨count, rfl⟩
  | coded count positive _ ll ofc ml _ =>
    exact .inr ⟨_, _, _, _, _, _, _, _, count, positive, ll, ofc, ml, by simp, rfl⟩

/-- For a determinate table relation, the section layout is determined by
its bytes: the empty section, or the count, mode byte, three tables and the
reverse bitstream. -/
theorem layout_unique {relation : TableRelation} (determinate : Determinate relation)
    {input : List UInt8} {result result' : Section}
    (wire : SectionLayout relation input result) (wire' : SectionLayout relation input result') :
    result = result' := by
  rcases layout_cases wire with ⟨count, rfl⟩ |
      ⟨encoded, ll, ofc, ml, stream, mode, count, tables, countWire, positive, llWire, ofcWire,
        mlWire, rfl, rfl⟩ <;>
    rcases layout_cases wire' with ⟨count', rfl⟩ |
      ⟨encoded', ll', ofc', ml', stream', mode', count'', tables', countWire', positive', llWire',
        ofcWire', mlWire', same, rfl⟩
  · rfl
  · have := count_unique (rest := []) (rest' := mode' :: (ll' ++ (ofc' ++ (ml' ++ stream'))))
      count countWire' (by rw [same, List.append_nil])
    omega
  · have := count_unique (rest := mode :: (ll ++ (ofc ++ (ml ++ stream)))) (rest' := [])
      countWire count' (by rw [List.append_nil])
    omega
  · obtain ⟨rfl, rfl, same⟩ := count_unique countWire countWire' same
    simp only [List.cons.injEq] at same
    obtain ⟨rfl, same⟩ := same
    obtain ⟨rfl, same, ll⟩ := determinate _ _ _ _ _ _ _ _ llWire llWire'
      (by simpa [List.append_assoc] using same)
    obtain ⟨rfl, same, ofc⟩ := determinate _ _ _ _ _ _ _ _ ofcWire ofcWire'
      (by simpa [List.append_assoc] using same)
    obtain ⟨rfl, rfl, ml⟩ := determinate _ _ _ _ _ _ _ _ mlWire mlWire' same
    cases tables; cases tables'
    simp only at ll ofc ml
    rw [ll, ofc, ml]

end Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Unique
