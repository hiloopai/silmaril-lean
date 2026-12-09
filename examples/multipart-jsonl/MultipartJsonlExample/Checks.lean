module

public import MultipartJsonlExample.Page1

open Silmaril.Formats.Multipart

-- A separate page also supports direct readback, including the unterminated JSON null.
example : MultipartJsonlExample.Page1.page.tokens.get? 1 =
    some (⟨⟨3⟩, ⟨⟨17⟩, 4⟩, false, .scalar none⟩ : Jsonl.Record) := by rfl

example : Jsonl.parse ⟨0⟩ ⟨0⟩ [] = .ok [] := rfl

-- Interior and final CR reach JsonWire as whitespace. Only LF advances the line index.
example : Jsonl.parse ⟨3⟩ ⟨17⟩ "[1,\r2]\r".toUTF8.data.toList =
    .ok [⟨⟨3⟩, ⟨⟨17⟩, 7⟩, false,
      .list (.cons (.scalar (some (.number ⟨false, 1, 0⟩)))
        (.cons (.scalar (some (.number ⟨false, 2, 0⟩))) .nil))⟩] := by rfl

-- The first text uses four octets, even though it has just three Unicode scalars.
example : Jsonl.parse ⟨0⟩ ⟨0⟩ "\"é\"\n\n{".toUTF8.data.toList =
    .error ⟨.blankLine, ⟨1⟩, ⟨⟨5⟩, 0⟩⟩ := by rfl

example : Jsonl.parse ⟨0⟩ ⟨0⟩ [13, 10] = .error ⟨.blankLine, ⟨0⟩, ⟨⟨0⟩, 1⟩⟩ := by rfl

example : Jsonl.parse ⟨0⟩ ⟨0⟩ [32, 10] = .error ⟨.invalidJson, ⟨0⟩, ⟨⟨0⟩, 1⟩⟩ := by rfl

example : Jsonl.parse ⟨2⟩ ⟨12⟩ [34, 255, 34, 10] =
    .error ⟨.invalidJson, ⟨2⟩, ⟨⟨12⟩, 3⟩⟩ := by rfl

example : Jsonl.parse ⟨0⟩ ⟨0⟩ "[1,\n2]".toUTF8.data.toList =
    .error ⟨.invalidJson, ⟨0⟩, ⟨⟨0⟩, 3⟩⟩ := by rfl

example : plan ⟨0, 1⟩ [] = .error .zeroLimit := by rfl

example : plan ⟨2, 3⟩ [1, 4] = .error (.itemSize ⟨1⟩ 4) := by rfl

example : plan ⟨10, 3⟩ [2, 2] =
    .ok [⟨0, ⟨0⟩, 1, ⟨⟨0⟩, 2⟩⟩, ⟨1, ⟨1⟩, 1, ⟨⟨2⟩, 2⟩⟩] := by rfl
