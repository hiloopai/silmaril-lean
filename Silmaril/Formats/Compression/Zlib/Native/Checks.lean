module

import Silmaril.Formats.Compression.Zlib.Native.Thms
import Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64.Checks
import Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64.Thms
meta import Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64.Defs

namespace Silmaril.Formats.Compression.Zlib.Native

open ScalarABI (Target)

example : PointerIn Target.x86_64SysV in_func := inferInstance
example : PointerTo.Target in_func = (voidp → TypedPtr (TypedPtr Byte) → uInt) := rfl
example : PointerDecl.nullable? gzFile = some true := rfl
example : Pointer.address (⟨42⟩ : gz_headerp) = 42 := rfl
#check_failure (inferInstance : PointerIn Target.i386SysV gzFile)
#check_failure (inferInstance : CLayout.HasType internal_state)
#check_failure (inferInstance : HasPointerInfo internal_state)
#check_failure (rfl : alloc_func = free_func)
#check_failure (rfl : voidp = voidpc)
example : PointerFree (Vector gzFile 0) := inferInstance
#check_failure (inferInstance : PointerFree (Vector gzFile 1))
example : pointerInfo (Vector internal_state 1) = .unknown := rfl

#guard (layoutOf z_stream).toPair == (112, 8)
#guard (layoutIn Target.win64 z_stream).toPair == (88, 8)
#guard (layoutIn Target.i386SysV z_stream).toPair == (56, 4)
#guard (layoutOf gz_header).toPair == (80, 8)
#guard (layoutOf gzFile_s).toPair == (24, 8)
#guard (PointerMeta.fields z_stream (0 : Fin 1)).direct.map Fin.val == [0, 3, 6, 7, 8, 9, 10]
#guard (PointerMeta.fields gz_header (0 : Fin 1)).either.map Fin.val == [4, 7, 9]

namespace V1_4.Linux64

example : PointerMeta.Full ct_data ScalarABI.CScalar := inferInstance
example : PointerMeta.Full gzFile_s ScalarABI.CScalar := inferInstance
example {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar] :
    PointerMeta.FullIn abi deflate_state ScalarABI.CScalar := inferInstance
example : pointerInfo ct_data = .free := PointerFree.free ct_data
example : PointerFree inflate_mode := inferInstance
example : HasConjLayoutTree gz_state ScalarABI.CScalar := inferInstance
#check_failure (inferInstance : HasConjLayoutTree deflate_state ScalarABI.CScalar)

example : CReflect.CTypeLike deflate_state ScalarABI.CScalar := inferInstance
example : CReflect.CTypeLikeIn Target.x86_64SysV inflate_state ScalarABI.CScalar := inferInstance
example : PointerTo.Target compress_func = (TypedPtr deflate_state → Int32 → block_state) := rfl
example (s : inflate_state) : (inflate_state.reflectedFields inflate_state.field.codes).get s =
    s.codes := rfl
#check_failure (rfl : Native.internal_state = deflate_state)
#guard (layoutOf gz_state).toPair == (248, 8)
#guard (layoutOf deflate_state).toPair == (5968, 8)
#guard (layoutOf inflate_state).toPair == (7176, 8)
#guard gz_state.defaultLayout.offset gz_state.field.strm == 136
#guard deflate_state.defaultLayout.offset deflate_state.field.sym_buf == 5888
#guard inflate_state.defaultLayout.offset inflate_state.field.codes == 1384
#guard CtFreqCode.variant (.code 42) == 1
#guard (CEnum.variant inflate_mode.HEAD).val == 0
#guard (CEnum.flatten inflate_mode.HEAD : UInt32) == 16180
#guard (CEnum.index? inflate_mode (0 : UInt32)).isNone

end V1_4.Linux64
end Silmaril.Formats.Compression.Zlib.Native
