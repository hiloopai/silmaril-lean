module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Delta.Writer.Defs

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer.TestFixture

open Stream.Mixed.Signed.Writer (RecordColumn)
open Values.Delta.Writer (Input)

def numericIndex : DictionaryIndexType := ⟨.i8, false⟩

def runText := String.ofList (List.replicate 64 'z')

private def repeatRows {α : Type} (pattern : List α) : List α := (List.replicate 8 pattern).flatten

private def record (amount name : List (Option Int)) (label : List (Option String)) : List RecordColumn :=
  [.utf8 (repeatRows label), .indices (repeatRows amount), .int32 (List.replicate 32 (some 0)),
    .indices (repeatRows name)]

def first : List RecordColumn :=
  record [some 36, some 35, none, some 1] [some 2, some 3, some 4, some 1] [some "雪", none, some "", some "é"]

def input : Input :=
  ⟨[.plain ⟨"label", true, .utf8⟩,
    .dictionary ⟨"amount", true, 0, false⟩ .int32 numericIndex
      (.int32 [some (-2147483648), none, some 2147483647, some (-7)]),
    .plain ⟨"count", false, .int32⟩,
    .dictionary ⟨"name", false, 1, false⟩ .utf8 ⟨.i16, true⟩ (.utf8 [some "α", none])],
   [(0, .int32 (List.replicate 32 (some (-1)))),
    (1, .utf8 [some runText, none, some ""]),
    (0, .int32 [some 17, none])],
   [first, record [some 0, some 1, none, some 2] [some 1, some 0, some 2, some 3]
    [some "", some "雪", none, some "α"], [.utf8 [], .indices [], .int32 [], .indices []]]⟩

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Writer.TestFixture
