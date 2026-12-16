module

public import Silmaril.Elf.CAbi.EntryHeader.Reflect.Defs
public import Silmaril.Prelude.PointerMeta.Full

@[expose] public section
namespace Silmaril.Elf.CAbi.EntryHeader

@[instance_reducible] def Word.evidence (wide : Bool) : HasPointerInfo (Word wide) := by
  cases wide <;> infer_instance

instance (k : Kind) : PointerMeta.Children (Checked k) where
  child _ f := Word.evidence (k.wide f)
  policy := .payloads

theorem Checked.pointerFree (k : Kind) : PointerFree (Checked k) := by
  cases k <;> decide +kernel

end Silmaril.Elf.CAbi.EntryHeader
