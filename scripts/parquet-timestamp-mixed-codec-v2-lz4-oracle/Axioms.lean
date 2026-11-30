module

import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Dictionary.Snappy.Thms

open Silmaril.Formats.Parquet.Timestamp.Leaf
open Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw

#print axioms openLeaf_wire
#print axioms selectedCodec_original
#print axioms readGroup_base_agrees
#print axioms readGroup_lz4Raw_agrees
#print axioms readLz4RawGroup_optional_agrees
#print axioms readLz4RawGroup_required_agrees
#print axioms readGroup_wire
#print axioms trace_first_error
#print axioms trace_eos
#print axioms trace_lz4Raw_page_error
#print axioms convert_first_error
#print axioms convert_readback
#print axioms MixedCodec.V2.WithUncompressed.readGroup_wire
#print axioms Lz4Raw.Dictionary.V2.checkGroup_wire
#print axioms Lz4Raw.Dictionary.V2.data_wire
#print axioms Lz4Raw.Dictionary.V2.Required.checkGroup_wire
#print axioms Lz4Raw.Dictionary.V2.Required.page_wire
#print axioms Lz4Raw.Dictionary.V2.Required.readGroup_first_page_error
#print axioms Dictionary.Snappy.readEntriesWithCodec_wire

example (bound : Bound) (_optional : bound.binding.leaf.repetition = some .optional)
    (_other : Selection) : True := by
  fail_if_success have _ : Selection := ⟨bound, _optional⟩
  fail_if_success have _ : Selection := ⟨bound, _other.property⟩
  trivial
