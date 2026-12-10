# Stored weight layouts

`Silmaril.Formats.SafeTensors.Defs` and `Silmaril.Formats.GGUF.Defs` check
decoded header facts against a supplied file size. Both return named,
file-relative, half-open `Silmaril.Formats.Span`s in the supplied tensor order.
The models take the decoded header and its encoded length as premises. They
operate on sizes and offsets only. Parsing, inspecting payload bytes,
interpreting values, and running models are outside their scope.
[SafeTensors definitions](../../../Silmaril/Formats/SafeTensors/Defs.lean) ·
[GGUF definitions](../../../Silmaril/Formats/GGUF/Defs.lean) ·
[Span](../../../Silmaril/Formats/Binary/Defs.lean)

## SafeTensors

The little-endian, row-major subset admits `U8`, `F16`, `BF16`, `F32`, and `I64`
with byte widths 1, 2, 2, 4, and 8. The element count is the product of the
extents in `Nat`. The empty product is one for a scalar, and any zero extent
makes the count zero. `jsonBytes` is the advertised unsigned 64-bit length of
the JSON header including its padding. Tensor offsets are relative to byte
`8 + jsonBytes`. Each span has exactly the number of bytes implied by its
shape and dtype. The spans partition the remaining file, with neither
overlaps nor holes. Empty spans may repeat at a boundary of this partition,
including either end of the data buffer. An empty span inside a nonempty span
is rejected. This matches the reference validator's ordering by `(BEGIN, END)`.
The reserved `__metadata__` map has its own string-to-string entries and
duplicate keys are rejected within each namespace. The model uses mathematical
arithmetic and leaves implementation resource caps to callers.
[SafeTensors format](https://github.com/huggingface/safetensors/blob/96ad0374955c25d82ce2ed588278ab955357a3a8/README.md#format) ·
[Reference validator](https://github.com/huggingface/safetensors/blob/96ad0374955c25d82ce2ed588278ab955357a3a8/safetensors/src/tensor.rs#L701)

## GGUF

The subset is GGUF v3, little-endian, with `F32` (type 0) and `Q4_0` (type 2).
Tensor names are unique and use 1–64 UTF-8 bytes. Shapes contain one to four
positive 64-bit extents. The first stored extent is the contiguous row width.
Each `Q4_0` block covers 32 elements in that row and occupies 18 bytes,
including a two-byte scale. The checker requires the row width to be divisible
by 32 before sizing each row and multiplying by the remaining extents.
[GGUF file structure](https://github.com/ggml-org/ggml/blob/bb877c0c51f38c52ee2d5e41d58e3d0c20f3fed4/docs/gguf.md#file-structure) ·
[Q4_0 block definition](https://github.com/ggml-org/ggml/blob/bb877c0c51f38c52ee2d5e41d58e3d0c20f3fed4/src/ggml-common.h#L194-L199)

The metadata projection contains `general.alignment` and
`general.quantization_version` as optional `uint32` values. Omitted alignment
means 32 bytes. The checker follows the spec's positive multiple-of-eight
alignment rule. The reference ggml reader further requires a power of two.
Quantized tensors require the quantization version key. Its value is opaque to
this layout check, and architecture metadata lies outside the projection.
The data section starts at the first aligned file position at or after the
end of the directory, including for an empty directory. Each tensor offset
is aligned relative to that start. Exact payload intervals must be contained
and disjoint. Gaps and trailing bytes may accommodate padding and are outside
those intervals. Checking padding bytes or enforcing a writer's packing order
requires a stronger profile.
[Standardized metadata](https://github.com/ggml-org/ggml/blob/bb877c0c51f38c52ee2d5e41d58e3d0c20f3fed4/docs/gguf.md#standardized-key-value-pairs) ·
[Reference alignment check](https://github.com/ggml-org/ggml/blob/bb877c0c51f38c52ee2d5e41d58e3d0c20f3fed4/src/gguf.cpp#L602-L618)

Specification artifact SHA-256s for the linked revisions:

| Artifact | SHA-256 |
| --- | --- |
| SafeTensors `../README.md` | `3804622a6a1be3e96d0307cd0aadcbb7fff30f4463fb5beffe378e39931a2cf5` |
| SafeTensors `tensor.rs` | `bcf1e75c73d150ca5e1a3756581619f4fb6c447d1da12462bb0bdb1f054ebf66` |
| ggml `gguf.md` | `64caa0360e093f1ff66bfa67016d24879b8d23acaf11095c0410ab778a2cb2a9` |
| ggml `ggml-common.h` | `0061131b615c5721fc88a78feeb22c1f8c450f1c2646a317d80796a653bf595c` |
| ggml `gguf.cpp` | `bafdd5dff4e4c491925afd069b085b4baf8a97b704bde67d6fbc82a712a67084` |

## Shape and initializer vocabulary

The concrete extents use the same `List Nat` vocabulary as MLIR's
`Tensor.Shape`. An initializer can pair that shape with a dtype or quantized
encoding and a checked source span. Logical elements and axis labels belong
to the consumer's tensor model. The `Formats` region's dependency list keeps
these definitions independent of MLIR and of any graph or labeled axes model.
[Static tensor definitions](../../../Silmaril/SSA/MLIR/Tensor/Defs.lean) ·
[Region dependencies](../../../regions.toml)

Possible incremental extensions include a numeric NumPy `.npy` layout with
explicit dtype, byte order, and C or Fortran order. Object arrays involve
pickle, and `.npz` adds a ZIP container. ONNX external data could map an
initializer's expected byte count to a source identified by a relative
location and optional offset and length. Modern PyTorch checkpoints store
tensor storage records within ZIP64 and keep the pickled object description
in `data.pkl`. An inert container model could describe storage member ranges
independently of resolving that object description.
[NumPy format](https://numpy.org/doc/stable/reference/generated/numpy.lib.format.html) ·
[ONNX external data](https://onnx.ai/onnx/repo-docs/ExternalData.html) ·
[PyTorch serialization](https://pytorch.org/docs/2.6/notes/serialization.html#serialized-file-format-for-torch-save)

## Build

```sh
lake build --wfail +Silmaril.Formats.SafeTensors.Examples +Silmaril.Formats.GGUF.Examples
```

Lake discovers both formats and their examples through `Silmaril.Formats.+`.
Use direct imports of the `Defs` headers. Exposing them with `import Silmaril`
would require adding two `public import` lines in `Silmaril.lean`.
