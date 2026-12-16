module

public import Silmaril.Formats.Compression.Zlib.Native.Defs
public import Silmaril.Prelude.CEnum.Reflection.Pointer
public import Silmaril.Prelude.CUnion.Thms
import Silmaril.Prelude.ByteStruct.Derive
import Silmaril.Prelude.CEnum.Derive
import Silmaril.Prelude.CUnion.Derive

@[expose] public section
namespace Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64

abbrev uch := UInt8
abbrev uchf := uch
abbrev ush := UInt16
abbrev ushf := ush
abbrev ulg := uLong
abbrev Z_U8 := ulg
abbrev z_word_t := Z_U8
abbrev Pos := ush
abbrev Posf := Pos
abbrev IPos := UInt32

@[c_union]
inductive CtFreqCode where
  | freq (value : ush)
  | code (value : ush)

@[c_union]
inductive CtDadLen where
  | dad (value : ush)
  | len (value : ush)

@[c_struct]
structure ct_data where
  fc : CtFreqCode
  dl : CtDadLen

instance : HasPointerInfo ct_data := ⟨PointerMeta.stored ct_data⟩

abbrev ct_data_s := ct_data

@[c_struct]
structure static_tree_desc where
  static_tree : TypedPtr (Const ct_data)
  extra_bits : TypedPtr (Const intf)
  extra_base : Int32
  elems : Int32
  max_length : Int32

abbrev static_tree_desc_s := static_tree_desc

@[c_struct]
structure tree_desc where
  dyn_tree : TypedPtr ct_data
  max_code : Int32
  stat_desc : TypedPtr (Const static_tree_desc)

abbrev tree_desc_s := tree_desc

@[c_struct]
structure deflate_state where
  strm : z_streamp
  status : Int32
  pending_buf : TypedPtr Bytef
  pending_buf_size : ulg
  pending_out : TypedPtr Bytef
  pending : ulg
  wrap : Int32
  gzhead : gz_headerp
  gzindex : ulg
  method : Byte
  last_flush : Int32
  w_size : uInt
  w_bits : uInt
  w_mask : uInt
  window : TypedPtr Bytef
  window_size : ulg
  prev : TypedPtr Posf
  head : TypedPtr Posf
  ins_h : uInt
  hash_size : uInt
  hash_bits : uInt
  hash_mask : uInt
  hash_shift : uInt
  block_start : CLayout.Ranked .long Int64
  match_length : uInt
  prev_match : IPos
  match_available : Int32
  strstart : uInt
  match_start : uInt
  lookahead : uInt
  prev_length : uInt
  max_chain_length : uInt
  max_lazy_match : uInt
  level : Int32
  strategy : Int32
  good_match : uInt
  nice_match : Int32
  dyn_ltree : Vector ct_data_s 573
  dyn_dtree : Vector ct_data_s 61
  bl_tree : Vector ct_data_s 39
  l_desc : tree_desc_s
  d_desc : tree_desc_s
  bl_desc : tree_desc_s
  bl_count : Vector ush 16
  heap : Vector Int32 573
  heap_len : Int32
  heap_max : Int32
  depth : Vector uch 573
  sym_buf : TypedPtr uchf
  lit_bufsize : uInt
  sym_next : uInt
  sym_end : uInt
  opt_len : ulg
  static_len : ulg
  «matches» : uInt
  insert : uInt
  bi_buf : ush
  bi_valid : Int32
  bi_used : Int32
  high_water : ulg
  slid : Int32

abbrev internal_state := deflate_state

@[c_enum UInt32 (need_more = 0, block_done = 1, finish_started = 2, finish_done = 3)]
inductive block_state where
  | need_more | block_done | finish_started | finish_done

abbrev compress_func := TypedPtr (TypedPtr deflate_state → Int32 → block_state)

@[c_struct]
structure config where
  good_length : ush
  max_lazy : ush
  nice_length : ush
  max_chain : ush
  func : compress_func

abbrev config_s := config

end Silmaril.Formats.Compression.Zlib.Native.V1_4.Linux64
