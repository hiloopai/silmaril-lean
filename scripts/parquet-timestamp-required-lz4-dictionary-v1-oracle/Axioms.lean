module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Dictionary.Snappy.Thms
import Silmaril.Formats.Parquet.DictionaryIndex.Thms

open Silmaril.Formats.Parquet.Timestamp.Leaf
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required
open Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary

#print axioms openLeaf_wire
#print axioms planData_wire
#print axioms checkGroup_wire
#print axioms page_wire
#print axioms readGroup_wire
#print axioms readGroup_first_page_error
#print axioms readBound_reference
#print axioms convert_first_error
#print axioms convert_readback
#print axioms V1.checkSequence_wire
#print axioms V1.checkIndexBudgetWith_sound
#print axioms V2.checkIndexBudget_sound
#print axioms Dictionary.Snappy.readEntriesWithCodec_wire
#print axioms Silmaril.Formats.Parquet.DictionaryIndex.readIndices_ok_iff
#print axioms Silmaril.Formats.Parquet.DictionaryIndex.select_indices_lt

example (bound : Bound) (_required : bound.binding.leaf.repetition = some .required)
    (_other : Selection) (_optional : bound.ModernOptional) : True := by
  fail_if_success have _ : Selection := ⟨bound, _required⟩
  fail_if_success have _ := Internal.selectChunkFor {} bound (.lz4RawRequiredDictionary _required) 0
  fail_if_success have _ := Internal.selectChunkFor {} bound (.lz4RawRequiredDictionary _other.property) 0
  fail_if_success have _ := Internal.selectChunkFor {} bound (.lz4RawRequiredDictionary _optional) 0
  trivial
