module

import Silmaril.Formats.Arrow.StreamConcat.Thms
-- The shared native metadata suite also loads this existing audit module.
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Axioms

open Silmaril.Formats.Arrow.StreamConcat

#print axioms emit_size
#print axioms concat_left_error
#print axioms concat_right_error
#print axioms concat_readback
#print axioms concat_table_append
