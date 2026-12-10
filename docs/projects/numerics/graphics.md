# Graphics mathematics

[Shader](../../../Silmaril/Numeric/Graphics/Shader/Thms.lean) models typed
values and relative byte offsets. It has no dependency on a shader frontend,
ISA execution, hardware dispatch or timing model.

## Profiles

* [GLSL 4.60.8](https://github.com/KhronosGroup/OpenGL-Registry/blob/6af574a14089ccfee87efe230ebcdd8742859813/specs/gl/GLSLangSpec.4.60.pdf)
  §§4.1, 4.7.1, 5.4–5.6, 5.10, desktop core without extensions.
  SHA-256 `b22b0c0967a1254c8a3487394d8a3bf72cd8a35a872a43c8a01e03bab3eeb468`.
* [OpenGL 4.6 core](https://github.com/KhronosGroup/OpenGL-Registry/blob/6af574a14089ccfee87efe230ebcdd8742859813/specs/gl/glspec46.core.pdf)
  §7.6.2.2, standard block layout including the std430 exception.
  SHA-256 `a6f65e58cd8294188dc4d5cf9d2d581468f8f2e2282101149e14083d75ea9bee`.
* [WGSL, 28 November 2026 draft](https://www.w3.org/TR/2026/CRD-WGSL-20261128/)
  §§6.2.6–7, 9.2.2, 14.4.1 and 15.7 on vector and matrix types, alignment and size, swizzle
  assignment and floating point evaluation.
  HTML SHA-256 `a7b57bb37bf4912512211e1ee26b8c829a1a42f3c9f45b0970d61f5cf115f079`.

`VecType` and `MatType` require an availability proof. All dimensions range
from two to four independently. The aliases erase the proof and profile upon
construction. The WGSL flags mean f16 is supported and enabled, and the
`swizzle_assignment` language extension is supported, respectively.

| Concrete scalar | GLSL vectors / matrices | WGSL vectors / matrices |
| --- | --- | --- |
| bool, signed or unsigned 32-bit integer | bvec, ivec, uvec / — | vec / — |
| binary32 | vec / mat | vecNf / matCxRf |
| binary64 | dvec / dmat | — |
| binary16 | — | vecNh / matCxRh with f16 |

`vec4f` and `mat2x3f` name common binary32 carriers. GLSL spells these
`vec4` and `mat2x3`. The scalar encodings come from
[Binary](../../../Silmaril/Numeric/Ieee754/Defs.lean). This table excludes
abstract numerics, GLSL ES, extension scalar types and host-shareability rules.

## Values

`Shader.Vec n R` abbreviates [Numeric.Vec R n](../../../Silmaril/Numeric/Vec/Defs.lean),
a finite coordinate function. Splat and swizzle use its broadcast and gather. At three lanes it is exactly
[Vec3](../../../Silmaril/Prelude/Vec3/Defs.lean), including its dot and
right-handed cross product. The usual function norm on real triples is a
supremum norm. Use [Geometry3](../../../Silmaril/Prelude/Geometry3/Defs.lean)
for Euclidean length.

Construct vectors with `![x, y, …]` or `splat`, matrices with a tuple of
columns or GLSL's scalar `diagonal`. A swizzle is a tuple of bounded indices.
Reads may repeat. `write?` checks the profile and injectivity for a
multi-lane write, assuming a writable destination. `swizzle_write` and
`write_outside` specify simultaneous replacement. This omits syntax,
address spaces, references and memory races.

`Mat c r R` indexes column then row. Function addition, negation and
multiplication are pointwise. `rows` converts to Mathlib's matrix convention.
`mulVec`, `vecMul` and `product` contract the common dimension. Their sum
requires an additive commutative monoid. Composition over a semiring and
transpose reversal over a commutative semiring are exact algebraic laws.
They make no assertion of associativity for rounded arithmetic. Shader
precision, contraction, reassociation, subnormal and exceptional-value rules
depend on the operation and profile. Binary encodings alone imply no
bitwise GPU conformance.

## Floating buffer layouts

[Buffer](../../../Silmaril/Numeric/Graphics/Shader/Layout.lean) covers
column-major floating matrices and their column vectors at an aligned base.
Sizes and offsets are in bytes. `vecSize` counts payload. `stride` includes
padding and `matSize` reserves all column strides. For f32 a three-row column
has size 12 and alignment 16. A three-column, two-row matrix occupies 48
bytes in std140 and 24 in std430 or WGSL storage. The proofs check rounded
stride, component bounds and non-overlap for all six layout/scalar pairs.
The model excludes row-major storage, structures, explicit offsets,
WGSL uniform constraints, byte order and serialization. Std430 applies to
shader storage blocks here. [X86.Datatype.Packed](../../../Silmaril/X86/Datatype/Packed/Thms.lean)
handles complete low-lane-first bit tilings separately. Padded offsets do
not imply such a tiling.

## Hamilton rotations

[Rotation](../../../Silmaril/Numeric/Graphics/Rotation/Thms.lean) uses
[Mathlib's quaternions](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/mathlib4/Mathlib/Algebra/Quaternion.lean).
Neither language has a quaternion primitive. `Quaternion.equivTuple`
places the scalar first in **(w, x, y, z)** order. Multiplication is
Hamilton's product, `star` is conjugation, and `Quaternion.normSq` is
the sum of the four squared components. `embed_mul` identifies the
product of pure vectors with minus their dot product and their right-handed
cross product. Over an ordered field, `inverse?` rejects zero and otherwise
returns the conjugate divided by the squared norm with two-sided cancellation.

`act q v` extracts the vector part of `q * embed v * star q`. Its
scalar part vanishes. The squared Euclidean length scales by
`(Quaternion.normSq q)^2`. `rotate?` requires squared norm exactly one.
In that case length is preserved, conjugation undoes the action and the
column-major `toMat3 q` is orthogonal. Its columns are the images of the
coordinate axes. Matrix application agrees with the sandwich, and
`toMat3 (p * q)` acts by q first, then p. Negating q leaves the action
unchanged. These identities hold over commutative rings. The executable
rational example cycles the three axes. No normalization, interpolation
or extraction of a quaternion from a matrix is implied.

## Check

From the repository root with the pinned toolchain and dependencies, run

```bash
lake build --wfail Silmaril.Numeric.Graphics.{Shader,Rotation}.Examples
for file in Silmaril/{Numeric,Proofs/Numeric}/Graphics/{Shader,Rotation}/*.lean; do
  mod=${file%.lean}
  SILMARIL_REPLAY_MODULE=${mod//\//.} lake env lean tools/compiler-explorer/Replay.lean || exit 1
done
```
