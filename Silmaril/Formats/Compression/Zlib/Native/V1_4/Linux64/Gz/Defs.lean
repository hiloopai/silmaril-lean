module

public import Silmaril.Formats.Compression.Zlib.Native.Defs
import Silmaril.Prelude.ByteStruct.Derive

@[expose] public section
namespace Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64

@[c_struct]
structure gz_state where
  x : gzFile_s
  mode : Int32
  fd : Int32
  path : TypedPtr charf
  size : UInt32
  want : UInt32
  «in» : TypedPtr Byte
  out : TypedPtr Byte
  direct : Int32
  junk : Int32
  how : Int32
  again : Int32
  start : z_off64_t
  eof : Int32
  past : Int32
  level : Int32
  strategy : Int32
  reset : Int32
  skip : z_off64_t
  err : Int32
  msg : TypedPtr charf
  strm : z_stream

abbrev gz_statep := TypedPtr gz_state

end Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64
