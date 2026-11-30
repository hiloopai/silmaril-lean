module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Thms

open Silmaril.Formats.Parquet.Timestamp
open Silmaril.Formats.Parquet.Timestamp.Leaf

#print axioms Lz4Raw.Required.openLeaf_sound
#print axioms Lz4Raw.Required.readGroup_wire
#print axioms Lz4Raw.Required.readBound_reference
#print axioms Lz4Raw.Required.convert_readback
#print axioms selectRequiredLz4RawChunk_sound
#print axioms ScalarDispatch.checkGroupWith_exact
#print axioms Lz4Raw.exactPayload_lz4Raw
#print axioms Lz4Raw.exactPayload_v2Literal

example (bound : Leaf.Bound) (_required : bound.binding.leaf.repetition = some .required)
    (_other : Lz4Raw.Required.Selection) : True := by
  fail_if_success have _ : Lz4Raw.Required.Selection := ⟨bound, _required⟩
  fail_if_success have _ := Leaf.selectRequiredLz4RawChunk {} bound _required 0
  fail_if_success have _ := Leaf.Internal.selectChunkFor {} bound (.lz4RawRequiredPlain _required) 0
  fail_if_success have _ := Leaf.ScalarDispatch.readGroupWith {} {} bound (.lz4RawRequiredPlain _required) 0
  fail_if_success have _ := Leaf.selectRequiredLz4RawChunk {} bound _other.property 0
  trivial
