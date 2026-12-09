module

public import MultipartJsonlExample.Index
public import MultipartJsonlExample.Page0
public import MultipartJsonlExample.Page1
public import Silmaril.Data.IncludeBytes

@[expose] public section
namespace MultipartJsonlExample

open Silmaril.Formats.Multipart

def sourceBytes : List UInt8 := (include_bytes "../source.jsonl" : ByteArray).data.toList

theorem sourceBytes_eq : sourceBytes = Page0.page.wire ++ Page1.page.wire := by rfl

theorem sourceLength_eq : sourceBytes.length = manifest.source.byteCount := by rfl

theorem layout_eq : Jsonl.plan manifest.limits sourceBytes = .ok (manifest.groups.map (·.group)) :=
  by rfl

theorem groups_eq : manifest.groups =
    [⟨Page0.page.group, `MultipartJsonlExample.Page0⟩,
     ⟨Page1.page.group, `MultipartJsonlExample.Page1⟩] := by rfl

theorem convention_eq : (manifest.format, manifest.parser) = (Jsonl.formatV1, Jsonl.parserV1) := rfl

end MultipartJsonlExample
