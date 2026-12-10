# x86 datatype views

## Raw lanes and bytes

Import [Packed.Defs](../../../../Silmaril/X86/Datatype/Packed/Defs.lean) for
the executable codec or [Packed.Thms](../../../../Silmaril/X86/Datatype/Packed/Thms.lean)
for its laws. The namespace is `Silmaril.X86.Datatype`.

A `Packed bits width` witness requires positive lane width and exact
divisibility. The carrier remains `BitVec bits`. The index ranges over
`Fin (bits / width)` and `width_eq` proves that the lane count times
the lane width equals the image width. Zero total bits give an empty view.

* `get_eq_extract` identifies lane `i` with the slice starting at
  `i * width`, the convention of the [AVX accessor](../../../../Silmaril/X86/Features/Ext/Avx/Semantics.lean).
  Reads and writes reuse [PackedNat](../../../../Silmaril/Prelude/PackedNat/Defs.lean).
* `get_put`, `get_put_ne` and `put_get` prove replacement, preservation
  of every other lane, and identity when writing back a read.
* `get_pack` and `pack_get` prove both directions of the correspondence
  between a whole image and a family of lanes. `ext` proves uniqueness.
* With width eight, `toBytes` and `ofBytes` take an explicit byte order.
  The byte family has exactly `bits / 8` entries. Index zero selects the
  low byte in little-endian order and the high byte in big-endian order.
  `toBytes_eq_extract` gives the bit offset. Both round trips hold even
  for uninterpreted bits. Use `List.ofFn` to enumerate the bytes.

The codec orders the entire image. It says nothing about physical register
size, address, alignment, padding, which lanes an operation uses, or what
happens to the other lanes. It imports no instruction or memory model.

[Executable examples](../../../../Silmaril/X86/Datatype/Packed/Examples.lean)
check both byte orders, replacement and rejection of a partial tiling.

```sh
lake build --wfail +Silmaril.X86.Datatype.Packed.Examples
lake env leanchecker --fresh Silmaril.X86.Datatype.Packed.Examples
```
