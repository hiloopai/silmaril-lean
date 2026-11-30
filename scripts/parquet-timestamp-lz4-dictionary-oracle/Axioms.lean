module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Dictionary.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Dictionary.Snappy.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Thms

open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary

#print axioms Lz4Raw.openLeaf_sound
#print axioms Leaf.openLeaf_sound
#print axioms Leaf.bind_sound
#print axioms V1.openLeaf_wire
#print axioms V1.planData_wire
#print axioms V1.checkGroup_wire
#print axioms V1.readGroup_wire
#print axioms V1.readBound_reference
#print axioms V1.convert_readback
#print axioms Leaf.Dictionary.Snappy.readEntriesWithCodec_wire
#print axioms Leaf.Dictionary.data_decodes
#print axioms Leaf.Fallback.Snappy.plain_decodes

example (bound : Leaf.Bound) (_optional : bound.binding.leaf.repetition = some .optional)
    (_other : V1.Selection) : True := by
  fail_if_success have _ : V1.Selection := ⟨bound, _optional⟩
  fail_if_success have _ := Leaf.Internal.selectChunkFor {} bound (.lz4RawDictionary _optional) 0
  fail_if_success have _ := Leaf.Internal.selectChunkFor {} bound (.lz4RawDictionary _other.property) 0
  trivial
