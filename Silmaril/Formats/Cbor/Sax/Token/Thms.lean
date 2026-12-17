module

public import Silmaril.Formats.Cbor.Sax.Token.Defs
import Silmaril.Proofs.Formats.Cbor.Sax.Token.Read

/-! # Exact token language and accounting of partial input -/

public section

namespace Silmaril.Formats.Cbor.Sax.Token

theorem step_bytes {s x p} (h : step s x = some p) :
    p.bytes = (Progress.more s).bytes ++ [x] :=
  Silmaril.Proofs.Formats.Cbor.Sax.Token.step_bytes h

theorem read_append (p : Progress) (xs ys : List UInt8) :
    read p (xs ++ ys) = (read p xs).bind (fun q => read q ys) :=
  Silmaril.Proofs.Formats.Cbor.Sax.Token.read_append p xs ys

theorem read_bytes {p q bs} (h : read p bs = some q) :
    q.bytes = p.bytes ++ bs :=
  Silmaril.Proofs.Formats.Cbor.Sax.Token.read_bytes h

theorem read_encode (e : Event) (ht : IsToken e) (hb : e.Bounded) :
    read (.more .start) e.encode = some (.token e) :=
  Silmaril.Proofs.Formats.Cbor.Sax.Token.read_encode e ht hb

/-- Exact bytes for one completed token. An opening event can itself be a token. -/
theorem read_iff (bs : List UInt8) (e : Event) :
    read (.more .start) bs = some (.token e) ↔ IsToken e ∧ e.Bounded ∧ bs = e.encode :=
  Silmaril.Proofs.Formats.Cbor.Sax.Token.read_iff bs e

end Silmaril.Formats.Cbor.Sax.Token

end
