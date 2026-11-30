module

import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Thms
import Silmaril.Formats.Parquet.Timestamp.Leaf.Thms
import Silmaril.Formats.Parquet.ScalarPage.Thms
import Silmaril.Formats.Parquet.Timestamp.Page.Thms

open Silmaril.Formats.Parquet.Timestamp.Leaf

#print axioms Lz4Raw.openLeaf_sound
#print axioms Lz4Raw.readGroup_wire
#print axioms Lz4Raw.exactPayload_lz4Raw
#print axioms Lz4Raw.exactPayload_v2Literal
#print axioms Lz4Raw.readGroup_first_page_error
#print axioms Lz4Raw.readBound_reference
#print axioms Lz4Raw.readAll_first_error
#print axioms selectLz4RawChunk_sound
#print axioms ScalarDispatch.checkGroupWith_exact
#print axioms ScalarDispatch.readGroupWith_wire
#print axioms ScalarDispatch.readGroupWith_first_page_error
#print axioms Silmaril.Formats.Parquet.ScalarPage.prepareFor_sound
#print axioms Silmaril.Formats.Parquet.Timestamp.Page.parameters_sound
