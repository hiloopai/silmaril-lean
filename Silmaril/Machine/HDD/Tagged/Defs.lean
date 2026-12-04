module

public import Silmaril.Machine.HDD.Defs
public import Silmaril.Prelude.Bytes.Tagged.Defs

/-! # Sparse disk images as tagged byte trees

`File.Denotes f t` relates a finite sparse HDD image (`Machine.HDD.File`) to a tagged byte
tree `t : TBytes α n`: the file has logical length `n` and its logical bytes are `t.bytes`.
The tree's leaves are parser tokens of any positive width; nothing aligns them to pages,
so a token may straddle page boundaries and zero subtrees.

The value model is the HDD one, made explicit in `Silmaril.Machine.HDD.Tagged.Thms`:

* **EOF clipping**: `readRange` returns only bytes before `n`; physical bytes past `n` in
  the last page are not part of `t` and are never read.
* **Tail padding**: `readPadded` and `readByte` supply zeros at and past `n`.
* **Sparse default**: a `Tree.zero` subtree inside `[0, n)` denotes zero bytes, which `t`
  must then contain explicitly (`t` has no sparse constructor).

`File.denotesCheck` is a kernel-evaluable sufficient check.
-/

@[expose] public section

namespace Silmaril.Machine.HDD.File

universe u

variable {pageLog : Nat} {α : Type u} {n : Nat}

/-- The file's logical bytes are exactly the tree's bytes. -/
def Denotes (f : File pageLog) (t : TBytes α n) : Prop := f.byteLength = n ∧ f.toList = t.bytes

/-- A sufficient check of `Denotes` with `w`-byte windows on the sparse reader (no dense
expansion of the tree; the read is clipped at EOF, so physical bytes past `byteLength` are
never compared). Soundness is `denotes_of_check`; completeness is not claimed. -/
def denotesCheck (w : Nat) (f : File pageLog) (t : TBytes α n) : Bool :=
  f.byteLength == n && KBytes.sameBytes w (f.readRange 0 n) t.toKBytes

end Silmaril.Machine.HDD.File
