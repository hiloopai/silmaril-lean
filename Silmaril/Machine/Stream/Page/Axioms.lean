module

import Silmaril.Machine.Stream.Page.Thms

open Silmaril.Streams

#print axioms FixedBits.bitVecEquiv
#print axioms FixedBits.packedWordEquiv
#print axioms FixedBits.packedLEEquiv
#print axioms FixedBits.toBitVec_cat
#print axioms FixedBits.toBitVec_slice
#print axioms FixedBits.toList_ofBitVec
#print axioms FixedBits.toBytes_toByteAligned_ofPackedLE
#print axioms FixedBits.toListLE_toPackedLE
#print axioms FixedBits.getByte_toPackedLE
#print axioms FixedBits.get_ofPackedLE
#print axioms FixedBits.getByte_word_reverse
#print axioms PageContent.ofPage_eq_iff
#print axioms PageContent.packedEquiv
#print axioms PageContent.fixedBitsEquiv
#print axioms PageContent.depthEquiv
#print axioms PageContent.page4KEquiv
#print axioms PageContent.get_toByteStream_of_ge
#print axioms PageContent.get_toFixedBits
#print axioms PageContent.toBytes_toFixedBits
#print axioms PageContent.toBytes_ofPage
#print axioms PageContent.read_ofFixedBits
#print axioms PageContent.toPackedLE_toFixedBits
#print axioms PageContent.toFixedBits_compose
#print axioms PageContent.toFixedBits_left
#print axioms PageContent.toFixedBits_right
