module

public import Silmaril.Prelude.ByteStruct.Thms
import Silmaril.Prelude.ByteStruct.Derive

@[expose] public section
namespace Silmaril.Formats.Compression.Zlib.Native

inductive Void
inductive Const (α : Type)
inductive internal_state

abbrev Byte := UInt8
abbrev uInt := UInt32
abbrev uLong := CLayout.Ranked .unsignedLong UInt64
abbrev Bytef := Byte
abbrev charf := CLayout.Ranked .char Int8
abbrev intf := Int32
abbrev uIntf := uInt
abbrev uLongf := uLong
abbrev voidpc := TypedPtr (Const Void)
abbrev voidp := TypedPtr Void
abbrev voidpf := voidp
abbrev z_size_t := uLong
abbrev Z_U4 := uInt
abbrev z_crc_t := Z_U4
abbrev z_off_t := CLayout.Ranked .long Int64
abbrev z_off64_t := z_off_t

abbrev alloc_func := TypedPtr (voidpf → uInt → uInt → voidpf)
abbrev free_func := TypedPtr (voidpf → voidpf → Unit)
abbrev in_func := TypedPtr (voidp → TypedPtr (TypedPtr Byte) → uInt)
abbrev out_func := TypedPtr (voidp → TypedPtr Byte → uInt → Int32)

@[c_struct]
structure z_stream where
  next_in : TypedPtr Bytef
  avail_in : uInt
  total_in : uLong
  next_out : TypedPtr Bytef
  avail_out : uInt
  total_out : uLong
  msg : TypedPtr charf
  state : TypedPtr internal_state
  zalloc : alloc_func
  zfree : free_func
  «opaque» : voidpf
  data_type : Int32
  adler : uLong
  reserved : uLong

abbrev z_stream_s := z_stream
abbrev z_streamp := TypedPtr z_stream

@[c_struct]
structure gz_header where
  text : Int32
  time : uLong
  xflags : Int32
  os : Int32
  extra : TypedPtr Bytef
  extra_len : uInt
  extra_max : uInt
  name : TypedPtr Bytef
  name_max : uInt
  comment : TypedPtr Bytef
  comm_max : uInt
  hcrc : Int32
  done : Int32

abbrev gz_header_s := gz_header
abbrev gz_headerp := TypedPtr gz_header

@[c_struct]
structure gzFile_s where
  «have» : UInt32
  next : TypedPtr Byte
  pos : z_off64_t

abbrev gzFile := TypedPtr gzFile_s

end Silmaril.Formats.Compression.Zlib.Native
