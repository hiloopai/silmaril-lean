module

public import Silmaril.Machine.Page.Stream.Defs
public import Silmaril.Machine.PageStorage.Defs
public import Silmaril.Prelude.Stream.Lowering.Thms
import Silmaril.Machine.PageStorage.Thms
import Silmaril.Proofs.Machine.Page.Stream
import Init.Omega

/-! # The stream view of a compressed page agrees with its byte order -/

public section

namespace Silmaril.Machine.Page

open Silmaril.Streams
open Silmaril.Machine.PageStorage (toListLE)

theorem toByteStream_get_eq {h : Nat} (p : Page h) (i : Nat) :
    (toByteStream p).get i = (toListLE p).getD i 0 :=
  Silmaril.Proofs.Machine.Page.toByteStream_get_eq p i

/-- Lowering preserves the page storage byte order, from the left half to the right. -/
@[simp] theorem lowered_toBytes {h : Nat} (p : Page h) :
    (StreamLowering.toByteAligned p ⟨2 ^ h, rfl⟩).toBytes = toListLE p := by
  apply StreamLowering.toBytes_toByteAligned_eq
  · rw [PageStorage.length_toListLE]; change 2 ^ h = 8 * 2 ^ h / 8; omega
  · exact fun i _ => toByteStream_get_eq p i

end Silmaril.Machine.Page
