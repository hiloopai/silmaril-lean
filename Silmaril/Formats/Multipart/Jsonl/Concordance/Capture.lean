module

import Silmaril.Formats.Multipart.Jsonl.Concordance.Defs
public meta import Silmaril.Formats.Multipart.Jsonl.Concordance.Defs
public meta import Lean.Elab.Command

/-! Capture one tracked file into named, independently reducible byte slices. The enclosing
Lake library must declare the path as a binary input in its `needs`. -/

namespace Silmaril.Formats.Multipart.Jsonl

open Lean Elab Command

/-- The lengths are requested cuts. The bytes, absolute offsets and EOF size are supplied
by elaboration from one read of the actual input. A separate kernel proof checks coverage. -/
elab "capture_jsonl_source " path:str " [" cuts:num,* "]" : command => do
  let file : System.FilePath := path.getString
  unless file.isAbsolute do
    throwErrorAt path "capture_jsonl_source requires an absolute file path"
  let bytes ← IO.FS.readBinFile file
  let size := Syntax.mkNumLit (toString bytes.size)
  let sizeName := mkIdent `capturedSize
  elabCommand (← `(@[expose] public def $sizeName : Nat := $size))
  let mut start := 0
  for cut in cuts.getElems do
    let count := cut.getNat
    unless 0 < count && count ≤ sourceChunkSize do
      throwErrorAt cut "expected a byte slice of length 1 to {sourceChunkSize}"
    let name := mkIdent (Name.mkSimple s!"sourceByte{start}")
    let origin := Syntax.mkNumLit (toString start)
    let items : Array (TSyntax `term) :=
      (bytes.extract start (start + count)).data.map fun b =>
        ⟨(Syntax.mkNumLit (toString b.toNat)).raw⟩
    elabCommand (← `(@[expose] public def $name : SourceSlice := ⟨$origin, [$items,*]⟩))
    start := start + count

end Silmaril.Formats.Multipart.Jsonl
