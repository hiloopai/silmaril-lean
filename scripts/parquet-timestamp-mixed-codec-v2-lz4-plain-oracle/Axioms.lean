module

import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.ScalarAndDictionary.Thms

open Silmaril.Formats.Parquet.Timestamp.Leaf
open Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain

#print axioms decodeV2Page_sound
#print axioms readPlainGroup_wire
#print axioms readPlainGroup_first_page_error
#print axioms readGroup_plain_agrees
#print axioms readGroup_existing_agrees
#print axioms readGroup_wire
#print axioms trace_first_error
#print axioms trace_eos
#print axioms convert_first_error
#print axioms convert_readback
#print axioms MixedCodec.V2.WithLz4Raw.openLeaf_wire
#print axioms ScalarAndDictionary.selectedColumn_ok_iff
#print axioms ScalarDispatch.checkGroupWith_exact
#print axioms Lz4Raw.readGroupWith_wire
#print axioms Lz4Raw.exactPayload_lz4Raw
#print axioms Lz4Raw.exactPayload_v2Literal
#print axioms Lz4Raw.Required.readGroup_wire
#print axioms Events.ToIpc.selectedBinding_exact
#print axioms MixedCodec.V2.WithLz4Raw.readGroup_wire

example (bound : Bound) (_optional : bound.binding.leaf.repetition = some .optional)
    (_other : Selection) : True := by
  fail_if_success have _ : Selection := ⟨bound, _optional⟩
  fail_if_success have _ : Selection := ⟨bound, _other.property⟩
  trivial
