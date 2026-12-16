module

public import Silmaril.Formats.Compression.Zlib.Native.Defs
public import Silmaril.Prelude.CEnum.Reflection.Pointer
import Silmaril.Prelude.ByteStruct.Derive
import Silmaril.Prelude.CEnum.Derive

@[expose] public section
namespace Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64

@[c_struct]
structure code where
  op : UInt8
  bits : UInt8
  val : UInt16

@[c_enum UInt32 (CODES = 0, LENS = 1, DISTS = 2)]
inductive codetype where
  | CODES | LENS | DISTS

@[c_enum UInt32 (
  HEAD = 16180, FLAGS = 16181, TIME = 16182, OS = 16183, EXLEN = 16184,
  EXTRA = 16185, NAME = 16186, COMMENT = 16187, HCRC = 16188, DICTID = 16189,
  DICT = 16190, TYPE = 16191, TYPEDO = 16192, STORED = 16193, COPY_ = 16194,
  COPY = 16195, TABLE = 16196, LENLENS = 16197, CODELENS = 16198, LEN_ = 16199,
  LEN = 16200, LENEXT = 16201, DIST = 16202, DISTEXT = 16203, MATCH = 16204,
  LIT = 16205, CHECK = 16206, LENGTH = 16207, DONE = 16208, BAD = 16209,
  MEM = 16210, SYNC = 16211)]
inductive inflate_mode where
  | HEAD | FLAGS | TIME | OS | EXLEN | EXTRA | NAME | COMMENT | HCRC | DICTID
  | DICT | TYPE | TYPEDO | STORED | COPY_ | COPY | TABLE | LENLENS | CODELENS
  | LEN_ | LEN | LENEXT | DIST | DISTEXT | MATCH | LIT | CHECK | LENGTH
  | DONE | BAD | MEM | SYNC

@[c_struct]
structure inflate_state where
  strm : z_streamp
  mode : inflate_mode
  last : Int32
  wrap : Int32
  reqwrap : Int32
  havedict : Int32
  flags : Int32
  dmax : UInt32
  check : uLong
  total : uLong
  head : gz_headerp
  reqbits : UInt32
  wbits : UInt32
  wsize : UInt32
  whave : UInt32
  wnext : UInt32
  window : TypedPtr Byte
  hold : uLong
  bits : UInt32
  length : UInt32
  offset : UInt32
  extra : UInt32
  lencode : TypedPtr (Const code)
  distcode : TypedPtr (Const code)
  lenbits : UInt32
  distbits : UInt32
  ncode : UInt32
  nlen : UInt32
  ndist : UInt32
  «have» : UInt32
  next : TypedPtr code
  lens : Vector UInt16 320
  work : Vector UInt16 288
  codes : Vector code 1444
  sane : Int32
  back : Int32
  was : UInt32

end Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64
