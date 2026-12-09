module

public import MultipartJsonlExample.Page0

public section
namespace MultipartJsonlExample

open Silmaril.Formats.Multipart

theorem selectedRecord : Page0.page.tokens.get? 1 =
    some (⟨⟨1⟩, ⟨⟨6⟩, 5⟩, true, .scalar (some (.number ⟨true, 120, -2⟩))⟩ : Jsonl.Record) := by
  rfl

end MultipartJsonlExample
