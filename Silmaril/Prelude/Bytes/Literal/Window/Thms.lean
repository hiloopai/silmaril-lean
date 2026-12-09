module

public import Silmaril.Prelude.Bytes.Literal.Window.Defs
public import Silmaril.Prelude.Bytes.Equiv.Defs
import Silmaril.Proofs.Prelude.Bytes.Literal.Window.Basic

public section

namespace Silmaril.KBytes.Literal

/-- Certify a named representation using an explicit equality for this source tree's slice.
The ordered endpoints and logical length provide the bounds check. -/
theorem window?_of_slice {source : Literal} {start stop size : Nat} {result : KBytes}
    (size_eq : source.bytes.len = size) (ordered : start ≤ stop)
    (fits : start + (stop - start) ≤ size)
    (slice_eq : source.bytes.slice start (stop - start) = result) :
    source.window? start stop = some result :=
  Proofs.Prelude.Bytes.Literal.window_of_slice size_eq ordered fits slice_eq

/-- A successful window has the requested bounds, valid caches and exactly the selected bytes. -/
theorem window?_spec {source : Literal} {start stop : Nat} {result : KBytes}
    (h : source.window? start stop = some result) :
    start ≤ stop ∧ stop ≤ source.bytes.len ∧ result.wf = true ∧
      result.len = stop - start ∧ result.toList = (source.bytes.toList.drop start).take (stop - start) :=
  Proofs.Prelude.Bytes.Literal.window_spec h

/-- Slicing any well-formed tree with the same source bytes gives a byte-equivalent window. -/
theorem window?_equiv_slice {source : Literal} {start stop : Nat} {result other : KBytes}
    (h : source.window? start stop = some result) (otherWf : other.wf = true)
    (sameBytes : source.bytes ≈ other) : result ≈ other.slice start (stop - start) :=
  Proofs.Prelude.Bytes.Literal.window_equiv_slice h otherWf sameBytes

end Silmaril.KBytes.Literal
