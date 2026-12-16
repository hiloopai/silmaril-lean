module

public import Silmaril.Wasm.Binary.Core.Readback.Thms
import Silmaril.Proofs.Wasm.Binary.Core.Readback.Basic

public section

namespace Silmaril.Proofs.Wasm.Binary.Core.Readback

open Silmaril.Wasm.Binary Core.Decode

-- Removing the sign bit preserves the number of available groups unless
-- the last group has just one bit. A nonnegative continuation has a
-- nonnegative tail because its low seven bits are strictly below 128.
private theorem unsigned {N bs i} (h : SN N bs i) (hw : N % 7 ≠ 1) (hi : 0 ≤ i) :
    UN (N - 1) bs i.toNat := by
  induction h with
  | pos b hb hn => exact UN.byte b (by omega) hn
  | neg b _ hb _ => omega
  | @cont N b bs j hb hn _ ih =>
    have := b.toNat_lt
    have tail := ih (by omega) (by omega)
    rw [show N - 7 - 1 = N - 1 - 7 by omega] at tail
    have all := UN.cont (N := N - 1) b hb (by omega) tail
    convert all using 1
    omega

theorem s33_u32 {bs : Bytes} {n : Nat} (h : S33 bs (n : Int)) : U32 bs n :=
  unsigned h (by decide) (by omega)

theorem vec_of_forall₂ {α β : Type} {G : Bytes → β → Prop} {R : α → β → Prop} {emit : α → Bytes}
    {xs : List α} {ys : List β} {nb : Bytes} (hn : U32 nb xs.length)
    (he : ∀ x y, R x y → G (emit x) y) (h : List.Forall₂ R xs ys) :
    Vec G (nb ++ xs.flatMap emit) ys := by
  refine Vec.mk (h.length_eq ▸ hn) ?_
  clear hn
  induction h with
  | nil => exact Seq.nil
  | cons hab _ ih => simpa using Seq.cons (he _ _ hab) ih

theorem run_prefix_iff {α : Type} {G : Bytes → α → Prop} {p : DecodeM α}
    (hs : Sound G p) (hc : Complete G p) {c : Cursor} {bs rest : Bytes} {a : α}
    (hp : c.pos ≤ c.bytes.size) (hr : c.rest = bs ++ rest) :
    p.run c = .ok (a, { c with pos := c.pos + bs.length }) ↔ G bs a := by
  refine ⟨fun h => ?_, fun h => hc h hp hr⟩
  obtain ⟨_, pre, eq, hg⟩ := hs h
  rw [rest_advance hr, hr] at eq
  exact (List.append_cancel_right eq).symm ▸ hg

end Silmaril.Proofs.Wasm.Binary.Core.Readback
