module

public import Silmaril.Proofs.Crypto.Blake3.Wide.Lanes
public import Silmaril.Proofs.Crypto.Blake3.Swar.Compress
import Mathlib.Tactic

/-! # One wide compression is `k` specification compressions

`rowsW k F` holds the specification states `F j` (`j < k`) as rows; `msgW k M` the message
words as planes. `round_rowsW`: one `Wide.round` is the specification `round` of every instance.
`stepW_eq`: one `stepW` is `compress32` of every instance.
-/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Wide

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Wide
open Silmaril.Crypto.Blake3.Swar (Rows Msg)

/-- `k` specification states as rows. -/
def rowsW (k : Nat) (F : Nat → Block) : Rows :=
  ⟨wrow k (fun l j => (F j)[l % 4]'(by omega)), wrow k (fun l j => (F j)[4 + l % 4]'(by omega)),
    wrow k (fun l j => (F j)[8 + l % 4]'(by omega)), wrow k (fun l j => (F j)[12 + l % 4]'(by omega))⟩

theorem g_wrow (k : Nat) (a b c d x y : Nat → Nat → UInt32) :
    Wide.g (width k).L ⟨wrow k a, wrow k b, wrow k c, wrow k d⟩ (wrow k x) (wrow k y) =
      ⟨wrow k (fun l j => (Swar.gU (a l j) (b l j) (c l j) (d l j) (x l j) (y l j)).a),
        wrow k (fun l j => (Swar.gU (a l j) (b l j) (c l j) (d l j) (x l j) (y l j)).b),
        wrow k (fun l j => (Swar.gU (a l j) (b l j) (c l j) (d l j) (x l j) (y l j)).c),
        wrow k (fun l j => (Swar.gU (a l j) (b l j) (c l j) (d l j) (x l j) (y l j)).d)⟩ := by
  simp only [Wide.g, add3_wrow, xor_wrow, add2_wrow, rotr_wrow k _ (show 16 < 32 by decide),
    rotr_wrow k _ (show 12 < 32 by decide), rotr_wrow k _ (show 8 < 32 by decide),
    rotr_wrow k _ (show 7 < 32 by decide)]
  rfl

theorem round_rowsW (k : Nat) (F M : Nat → Block) :
    Wide.round (width k) (rowsW k F) (msgW k M) = rowsW k (fun j => Blake3.round (F j) (M j)) := by
  have m0 : gather (width k).u (msgW k M).m0 (msgW k M).m2 (msgW k M).m4 (msgW k M).m6 =
      wrow k (fun l j => (M j)[2 * (l % 4)]'(by omega)) := rfl
  have m1 : gather (width k).u (msgW k M).m1 (msgW k M).m3 (msgW k M).m5 (msgW k M).m7 =
      wrow k (fun l j => (M j)[2 * (l % 4) + 1]'(by omega)) := rfl
  have m2 : gather (width k).u (msgW k M).m8 (msgW k M).m10 (msgW k M).m12 (msgW k M).m14 =
      wrow k (fun l j => (M j)[8 + 2 * (l % 4)]'(by omega)) := rfl
  have m3 : gather (width k).u (msgW k M).m9 (msgW k M).m11 (msgW k M).m13 (msgW k M).m15 =
      wrow k (fun l j => (M j)[9 + 2 * (l % 4)]'(by omega)) := rfl
  unfold Wide.round
  rw [m0, m1, m2, m3]
  simp only [rowsW, g_wrow, (lrot_wrow k _).1, (lrot_wrow k _).2.1, (lrot_wrow k _).2.2]
  simp only [Swar.round_eq_roundU]
  congr 1

theorem permute_msgW (k : Nat) (M : Nat → Block) :
    (msgW k M).permute = msgW k (fun j => Blake3.permute (M j)) := by
  simp only [msgW, Msg.permute, Blake3.permute, Vector.getElem_ofFn]
  rfl

theorem rounds_rowsW (k : Nat) (F M : Nat → Block) :
    Wide.rounds (width k) (rowsW k F) (msgW k M) =
      rowsW k (fun j => Swar.specRounds 7 (F j) (M j)) := by
  simp only [Wide.rounds, round_rowsW, permute_msgW, Swar.specRounds]

/-! ## Constant rows -/

theorem ones_eq (k : Nat) (c : Nat) :
    Nat.mul c (rep 1 64 k) = planeP 64 k (fun _ => c) := by
  rw [rep_eq (by decide), Nat.mul_eq, Nat.mul_comm, planeP_mul]
  exact planeP_congr fun _ _ => Nat.one_mul _

theorem iv32_eq : ∀ i < 8, iv32 i = (iv[i]!).toNat := by decide

theorem ivA_eq (k : Nat) : (width k).ivA = wrow k (fun l _ => iv[l % 4]'(by omega)) := by
  show gather (Nat.mul 64 k) (Nat.mul (iv32 0) (rep 1 64 k)) (Nat.mul (iv32 1) (rep 1 64 k))
    (Nat.mul (iv32 2) (rep 1 64 k)) (Nat.mul (iv32 3) (rep 1 64 k)) = _
  simp only [ones_eq, wrow, slots]
  rw [iv32_eq 0 (by decide), iv32_eq 1 (by decide), iv32_eq 2 (by decide), iv32_eq 3 (by decide)]
  rfl

/-- The initial state of `compressWide`, word by word. -/
def initial (inp : Input) : Block :=
  #v[inp.cv[0], inp.cv[1], inp.cv[2], inp.cv[3], inp.cv[4], inp.cv[5], inp.cv[6], inp.cv[7],
    iv[0], iv[1], iv[2], iv[3], inp.counter.toUInt32, (inp.counter >>> 32).toUInt32,
    inp.blockLen, inp.flags]

theorem stepW_eq (k : Nat) (inp : Nat → Input) :
    stepW (width k) (wrow k (fun l j => (inp j).cv[l % 4]'(by omega)))
        (wrow k (fun l j => (inp j).cv[4 + l % 4]'(by omega))) (wrow k (fun l j => dLane (inp j) l))
        (msgW k (fun j => (inp j).block)) =
      ⟨wrow k (fun l j => (compress32 (inp j))[l % 4]'(by omega)),
        wrow k (fun l j => (compress32 (inp j))[4 + l % 4]'(by omega)), 0, 0⟩ := by
  have e : (⟨wrow k (fun l j => (inp j).cv[l % 4]'(by omega)),
      wrow k (fun l j => (inp j).cv[4 + l % 4]'(by omega)), (width k).ivA,
      wrow k (fun l j => dLane (inp j) l)⟩ : Rows) = rowsW k (fun j => initial (inp j)) := by
    rw [ivA_eq]
    simp only [rowsW]
    congr 1
  unfold stepW
  rw [e, rounds_rowsW]
  simp only [rowsW, xor_wrow]
  simp only [compress32, Swar.compressWide_eq, Vector.getElem_ofFn, Swar.append_eta]
  congr 1

end Silmaril.Proofs.Crypto.Blake3.Wide
