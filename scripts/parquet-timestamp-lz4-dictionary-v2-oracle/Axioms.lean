module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Thms

open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary

#print axioms V2.openLeaf_wire
#print axioms V2.planData_wire
#print axioms V2.checkIndexBudget_sound
#print axioms V2.checkGroup_wire
#print axioms V2.body_wire
#print axioms V2.BodyWire.suffix_storage
#print axioms V2.data_wire
#print axioms V2.readGroup_wire
#print axioms V2.readBound_reference
#print axioms V2.convert_readback
#print axioms V1.readGroup_wire
#print axioms V1.convert_readback

example (bound : Leaf.Bound) (_optional : bound.binding.leaf.repetition = some .optional)
    (_other : V2.Selection) : True := by
  fail_if_success have _ : V2.Selection := ⟨bound, _optional⟩
  fail_if_success have _ := Leaf.Internal.selectChunkFor {} bound (.lz4RawDictionary _optional) 0
  fail_if_success have _ := Leaf.Internal.selectChunkFor {} bound (.lz4RawDictionary _other.property) 0
  trivial
