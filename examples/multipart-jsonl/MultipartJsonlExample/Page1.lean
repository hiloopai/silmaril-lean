module

public import Silmaril.Formats.Multipart.Jsonl.Defs

@[expose] public section
namespace MultipartJsonlExample.Page1

open Silmaril.Formats.Multipart

def page : Jsonl.Page where
  group := ⟨1, ⟨2⟩, 2, ⟨⟨12⟩, 9⟩⟩
  wire := [116, 114, 117, 101, 10, 110, 117, 108, 108]
  records := [⟨⟨2⟩, ⟨⟨12⟩, 4⟩, true, .scalar (some (.bool true))⟩,
    ⟨⟨3⟩, ⟨⟨17⟩, 4⟩, false, .scalar none⟩]
  wireSize := rfl
  recordCount := rfl
  decoded := by rfl

end MultipartJsonlExample.Page1
