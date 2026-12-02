module

public import Silmaril.Proofs.Crypto.Blake3.Swar.Lanes
import Mathlib.Tactic

/-! # One SWAR round is one specification round -/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Swar

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Swar

/-- Four words. -/
structure Q where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

/-- The specification's `mix`, on four words. -/
def gU (a b c d mx my : UInt32) : Q :=
  let a := a + b + mx
  let d := Word.rotateRight (d ^^^ a) 16
  let c := c + d
  let b := Word.rotateRight (b ^^^ c) 12
  let a := a + b + my
  let d := Word.rotateRight (d ^^^ a) 8
  let c := c + d
  let b := Word.rotateRight (b ^^^ c) 7
  ⟨a, b, c, d⟩

theorem g_rowU (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 x0 x1 x2 x3 y0 y1 y2 y3 : UInt32) :
    g ⟨rowU a0 a1 a2 a3, rowU b0 b1 b2 b3, rowU c0 c1 c2 c3, rowU d0 d1 d2 d3⟩ (rowU x0 x1 x2 x3)
        (rowU y0 y1 y2 y3) =
      ⟨rowU (gU a0 b0 c0 d0 x0 y0).a (gU a1 b1 c1 d1 x1 y1).a (gU a2 b2 c2 d2 x2 y2).a
          (gU a3 b3 c3 d3 x3 y3).a,
        rowU (gU a0 b0 c0 d0 x0 y0).b (gU a1 b1 c1 d1 x1 y1).b (gU a2 b2 c2 d2 x2 y2).b
          (gU a3 b3 c3 d3 x3 y3).b,
        rowU (gU a0 b0 c0 d0 x0 y0).c (gU a1 b1 c1 d1 x1 y1).c (gU a2 b2 c2 d2 x2 y2).c
          (gU a3 b3 c3 d3 x3 y3).c,
        rowU (gU a0 b0 c0 d0 x0 y0).d (gU a1 b1 c1 d1 x1 y1).d (gU a2 b2 c2 d2 x2 y2).d
          (gU a3 b3 c3 d3 x3 y3).d⟩ := by
  simp only [g, add3_rowU, xor_rowU, add2_rowU, rotr_rowU _ _ _ _ (show 16 < 32 by decide),
    rotr_rowU _ _ _ _ (show 12 < 32 by decide), rotr_rowU _ _ _ _ (show 8 < 32 by decide),
    rotr_rowU _ _ _ _ (show 7 < 32 by decide)]
  rfl

/-- The specification state as rows. -/
def rowsU (s : Block) : Rows :=
  ⟨rowU s[0] s[1] s[2] s[3], rowU s[4] s[5] s[6] s[7], rowU s[8] s[9] s[10] s[11],
    rowU s[12] s[13] s[14] s[15]⟩

/-- The specification message as words. -/
def msgU (m : Block) : Msg :=
  ⟨m[0].toNat, m[1].toNat, m[2].toNat, m[3].toNat, m[4].toNat, m[5].toNat, m[6].toNat, m[7].toNat,
    m[8].toNat, m[9].toNat, m[10].toNat, m[11].toNat, m[12].toNat, m[13].toNat, m[14].toNat,
    m[15].toNat⟩

/-- The specification round, through `gU`. -/
def roundU (s m : Block) : Block :=
  let c0 := gU s[0] s[4] s[8] s[12] m[0] m[1]
  let c1 := gU s[1] s[5] s[9] s[13] m[2] m[3]
  let c2 := gU s[2] s[6] s[10] s[14] m[4] m[5]
  let c3 := gU s[3] s[7] s[11] s[15] m[6] m[7]
  let d0 := gU c0.a c1.b c2.c c3.d m[8] m[9]
  let d1 := gU c1.a c2.b c3.c c0.d m[10] m[11]
  let d2 := gU c2.a c3.b c0.c c1.d m[12] m[13]
  let d3 := gU c3.a c0.b c1.c c2.d m[14] m[15]
  #v[d0.a, d1.a, d2.a, d3.a, d3.b, d0.b, d1.b, d2.b, d2.c, d3.c, d0.c, d1.c, d1.d, d2.d, d3.d, d0.d]

theorem block_eta (s : Block) : s = #v[s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7], s[8], s[9],
    s[10], s[11], s[12], s[13], s[14], s[15]] := by
  ext i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => omega

theorem mix_0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 mx my : UInt32) :
    mix #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 0 4 8 12 mx my =
      let q := gU x0 x4 x8 x12 mx my
      #v[q.a, x1, x2, x3, q.b, x5, x6, x7, q.c, x9, x10, x11, q.d, x13, x14, x15] := rfl

theorem mix_1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 mx my : UInt32) :
    mix #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 1 5 9 13 mx my =
      let q := gU x1 x5 x9 x13 mx my
      #v[x0, q.a, x2, x3, x4, q.b, x6, x7, x8, q.c, x10, x11, x12, q.d, x14, x15] := rfl

theorem mix_2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 mx my : UInt32) :
    mix #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 2 6 10 14 mx my =
      let q := gU x2 x6 x10 x14 mx my
      #v[x0, x1, q.a, x3, x4, x5, q.b, x7, x8, x9, q.c, x11, x12, x13, q.d, x15] := rfl

theorem mix_3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 mx my : UInt32) :
    mix #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 3 7 11 15 mx my =
      let q := gU x3 x7 x11 x15 mx my
      #v[x0, x1, x2, q.a, x4, x5, x6, q.b, x8, x9, x10, q.c, x12, x13, x14, q.d] := rfl

theorem mix_4 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 mx my : UInt32) :
    mix #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 0 5 10 15 mx my =
      let q := gU x0 x5 x10 x15 mx my
      #v[q.a, x1, x2, x3, x4, q.b, x6, x7, x8, x9, q.c, x11, x12, x13, x14, q.d] := rfl

theorem mix_5 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 mx my : UInt32) :
    mix #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 1 6 11 12 mx my =
      let q := gU x1 x6 x11 x12 mx my
      #v[x0, q.a, x2, x3, x4, x5, q.b, x7, x8, x9, x10, q.c, q.d, x13, x14, x15] := rfl

theorem mix_6 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 mx my : UInt32) :
    mix #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 2 7 8 13 mx my =
      let q := gU x2 x7 x8 x13 mx my
      #v[x0, x1, q.a, x3, x4, x5, x6, q.b, q.c, x9, x10, x11, x12, q.d, x14, x15] := rfl

theorem mix_7 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 mx my : UInt32) :
    mix #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] 3 4 9 14 mx my =
      let q := gU x3 x4 x9 x14 mx my
      #v[x0, x1, x2, q.a, q.b, x5, x6, x7, x8, q.c, x10, x11, x12, x13, q.d, x15] := rfl

theorem round_eq_roundU (s m : Block) : Blake3.round s m = roundU s m := by
  rw [block_eta s]
  simp only [Blake3.round, mix_0, mix_1, mix_2, mix_3, mix_4, mix_5, mix_6, mix_7]
  rfl

theorem round_rowsU (s m : Block) : Swar.round (rowsU s) (msgU m) = rowsU (Blake3.round s m) := by
  rw [round_eq_roundU]
  simp only [Swar.round, rowsU, msgU, gather_toNat, g_rowU, (laneRot_rowU _ _ _ _).1,
    (laneRot_rowU _ _ _ _).2.1, (laneRot_rowU _ _ _ _).2.2]
  rfl

theorem permute_msgU (m : Block) : (msgU m).permute = msgU (Blake3.permute m) := by
  simp only [msgU, Msg.permute, Blake3.permute, Vector.getElem_ofFn]
  rfl

end Silmaril.Proofs.Crypto.Blake3.Swar
