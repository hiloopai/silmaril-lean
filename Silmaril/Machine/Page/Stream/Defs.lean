module

public import Silmaril.Machine.Page.Defs
public import Silmaril.Prelude.Stream.Lowering.Defs

/-! # Compressed machine pages as streams

A height-`h` page has `2 ^ h` octets. The byte stream follows `Page.readFin`
within that extent and returns zero at and after EOF. Its bit stream starts
with the MSB of the byte at page offset zero.
-/

@[expose] public section

namespace Silmaril.Machine.Page

open Silmaril.Streams

/-- View a compressed page as an indexed byte stream. Each in-bounds query
reads the page along one path. -/
def toByteStream {h : Nat} (p : Page h) : ByteStream :=
  ⟨fun i => if hi : i < 2 ^ h then p.readFin ⟨i, hi⟩ else 0⟩

instance {h : Nat} : StreamLowering (Page h) :=
  StreamLowering.ofByteStream toByteStream (fun _ => 2 ^ h)
    (fun _ _ hi => by simp [toByteStream, Nat.not_lt_of_ge hi])

end Silmaril.Machine.Page
