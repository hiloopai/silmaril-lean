module

public import Silmaril.Formats.Compression.Zlib.Native.Defs
public import Silmaril.Prelude.PointerMeta.Full

@[expose] public section
namespace Silmaril.Formats.Compression.Zlib.Native

theorem stream_state_offset : z_stream.defaultLayout.offset z_stream.field.state = 56 :=
  by decide +kernel

theorem stream_state_type : (z_stream.reflectedFields z_stream.field.state).type =
    TypedPtr internal_state := rfl

theorem stream_alloc (s : z_stream) :
    (z_stream.reflectedFields z_stream.field.zalloc).get s = s.zalloc := rfl

theorem stream_alloc_width : Pointer.width alloc_func = (layoutOf alloc_func).size :=
  PointerDefault.width_eq

theorem stream_metadata : PointerMeta.Full z_stream ScalarABI.CScalar := by decide +kernel

end Silmaril.Formats.Compression.Zlib.Native
