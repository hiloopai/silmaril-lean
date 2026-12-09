module

import Silmaril.Prelude.Stream.Finite.Padding.Thms
import Silmaril.Prelude.Stream.Finite.Views.Thms

open Silmaril.Streams

#print axioms FiniteRaw.toList_eq_iff
#print axioms FiniteValid.ext_prefix
#print axioms FiniteValid.listEquiv
#print axioms isFinite_iff_exists_valid
#print axioms StreamRepresentation.byte
#print axioms StreamRepresentation.bitVec
#print axioms StreamRepresentation.uint16
#print axioms StreamRepresentation.uint32
#print axioms StreamRepresentation.uint64
#print axioms StreamRepresentation.bitVecBlocks
#print axioms StreamRepresentation.natBlocks
#print axioms StreamRepresentation.bitRanges
#print axioms StreamRepresentation.alignedRanges
#print axioms StreamRepresentation.byteRanges
#print axioms FiniteView.rawEquiv
#print axioms FiniteView.prefixSetoid_iff
#print axioms FiniteView.prefixQuotientEquiv
#print axioms ZeroWidthView.prefixQuotientEquiv
#print axioms ByteAligned.listEquiv
#print axioms ByteAlignedView.prefixQuotientEquiv
#print axioms PaddedBytes.finiteEquiv
