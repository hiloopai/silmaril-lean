/-! The variant ladder behind `Silmaril.Crypto.Blake3.Chunk1024.compress1024` (benchmark-only,
not proved; `variants1024.py` checks each against the Python reference). In the order tried:

* `chunkB`: `Wide.stepW` with the width-1 constants as a literal record; `Msg.ofNat` per block.
* `chunkC` / `chunkD`: literal masks; the sixteen words passed as arguments in permuted order to
  each round (no `Msg` structure, no `Msg.permute` chain); `D` extracts words into `let`s.
* `chunkE`: one definition per round with both `G`s inlined, rows as arguments.
* `chunkF`: `G` as a six-argument function (no input structure).
* `chunkG1`: `chunkE` with gathers and lane rotations inlined too: this is `compress1024`.
* `chunkG2`: two rounds per definition. `chunkG3` / `chunkG4`: continuation-passing rounds
  (`G4` = `G1` + continuations). `chunkG5`: `G1` with raw word extraction.
-/

namespace C1024
open Silmaril.Crypto.Blake3

/-- width-1 constants as literals -/
def W1 : Wide.Width := ⟨0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff,
  0x10000000000000000000000000000000000000000000000000000000000000001,
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 64, 128, 192, 1,
  0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667,
  0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f⟩

/-- B: Wide.stepW with literal record, Msg.ofNat per block. -/
def chunkB (root : Bool) (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := Wide.stepW W1 W1.ivA W1.ivB (Nat.add d 0x1000000000000000000000000000000000000000000000000) (Swar.Msg.ofNat v)
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (Wide.stepW W1 r.a r.b d (Swar.Msg.ofNat (Nat.shiftRight v (Nat.mul 512 t))))) 14 1 r
  let dl := if root then Swar.gather 0 0 64 10 else Nat.add d 0x2000000000000000000000000000000000000000000000000
  let r := Wide.stepW W1 r.a r.b dl (Swar.Msg.ofNat (Nat.shiftRight v 7680))
  Wide.pack r.a r.b

def gL (r : Swar.Rows) (mx my : Nat) : Swar.Rows :=
  Wide.g 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff r mx my
def lrot (x s : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.mul x 0x10000000000000000000000000000000000000000000000000000000000000001) s)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def gat (w x y z : Nat) : Nat := Wide.gather 64 w x y z

def roundW (r : Swar.Rows) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  let r := gL r (gat w0 w2 w4 w6) (gat w1 w3 w5 w7)
  let r := gL ⟨r.a, lrot r.b 64, lrot r.c 128, lrot r.d 192⟩ (gat w8 w10 w12 w14) (gat w9 w11 w13 w15)
  ⟨r.a, lrot r.b 192, lrot r.c 128, lrot r.d 64⟩

def rounds16 (r : Swar.Rows) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  let r := roundW r w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let r := roundW r w2 w6 w3 w10 w7 w0 w4 w13 w1 w11 w12 w5 w9 w14 w15 w8
  let r := roundW r w3 w4 w10 w12 w13 w2 w7 w14 w6 w5 w9 w0 w11 w15 w8 w1
  let r := roundW r w10 w7 w12 w9 w14 w3 w13 w15 w4 w0 w11 w2 w5 w8 w1 w6
  let r := roundW r w12 w13 w9 w11 w15 w10 w14 w8 w7 w2 w5 w3 w0 w1 w6 w4
  let r := roundW r w9 w14 w11 w5 w8 w12 w15 w1 w13 w3 w0 w10 w2 w6 w4 w7
  roundW r w11 w15 w5 w0 w1 w9 w8 w6 w14 w10 w2 w12 w3 w4 w7 w13

def stepC (a b d blk : Nat) : Swar.Rows :=
  let r := rounds16 ⟨a, b, 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667, d⟩
    (Swar.word blk 0) (Swar.word blk 1) (Swar.word blk 2) (Swar.word blk 3) (Swar.word blk 4) (Swar.word blk 5) (Swar.word blk 6) (Swar.word blk 7) (Swar.word blk 8) (Swar.word blk 9) (Swar.word blk 10) (Swar.word blk 11) (Swar.word blk 12) (Swar.word blk 13) (Swar.word blk 14) (Swar.word blk 15)
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩

/-- C: specialized literals, 16 word arguments, no Msg structure. -/
def chunkC (root : Bool) (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := stepC 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667
    0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f (Nat.add d 0x1000000000000000000000000000000000000000000000000) v
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (stepC r.a r.b d (Nat.shiftRight v (Nat.mul 512 t)))) 14 1 r
  let dl := if root then Swar.gather 0 0 64 10 else Nat.add d 0x2000000000000000000000000000000000000000000000000
  let r := stepC r.a r.b dl (Nat.shiftRight v 7680)
  Wide.pack r.a r.b

/-- D: like C but the block's words extracted once into lets (Nat.land/shiftRight). -/
def stepD (a b d blk : Nat) : Swar.Rows :=
    let w0 := Nat.land (Nat.shiftRight blk 0) 0xFFFFFFFF
  let w1 := Nat.land (Nat.shiftRight blk 32) 0xFFFFFFFF
  let w2 := Nat.land (Nat.shiftRight blk 64) 0xFFFFFFFF
  let w3 := Nat.land (Nat.shiftRight blk 96) 0xFFFFFFFF
  let w4 := Nat.land (Nat.shiftRight blk 128) 0xFFFFFFFF
  let w5 := Nat.land (Nat.shiftRight blk 160) 0xFFFFFFFF
  let w6 := Nat.land (Nat.shiftRight blk 192) 0xFFFFFFFF
  let w7 := Nat.land (Nat.shiftRight blk 224) 0xFFFFFFFF
  let w8 := Nat.land (Nat.shiftRight blk 256) 0xFFFFFFFF
  let w9 := Nat.land (Nat.shiftRight blk 288) 0xFFFFFFFF
  let w10 := Nat.land (Nat.shiftRight blk 320) 0xFFFFFFFF
  let w11 := Nat.land (Nat.shiftRight blk 352) 0xFFFFFFFF
  let w12 := Nat.land (Nat.shiftRight blk 384) 0xFFFFFFFF
  let w13 := Nat.land (Nat.shiftRight blk 416) 0xFFFFFFFF
  let w14 := Nat.land (Nat.shiftRight blk 448) 0xFFFFFFFF
  let w15 := Nat.land (Nat.shiftRight blk 480) 0xFFFFFFFF
  let r := rounds16 ⟨a, b, 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667, d⟩ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩

def chunkD (root : Bool) (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := stepD 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667
    0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f (Nat.add d 0x1000000000000000000000000000000000000000000000000) v
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (stepD r.a r.b d (Nat.shiftRight v (Nat.mul 512 t)))) 14 1 r
  let dl := if root then Swar.gather 0 0 64 10 else Nat.add d 0x2000000000000000000000000000000000000000000000000
  let r := stepD r.a r.b dl (Nat.shiftRight v 7680)
  Wide.pack r.a r.b

end C1024

namespace C1024
open Silmaril.Crypto.Blake3
/-- E: one round, both G inlined, rows as arguments. -/
def roundE (a b c d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  let ax1 := Nat.land (Nat.add (Nat.add a b) (gat w0 w2 w4 w6)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d ax1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cx1 := Nat.land (Nat.add c dx1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b cx1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ax2 := Nat.land (Nat.add (Nat.add ax1 bx1) (gat w1 w3 w5 w7)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dx1 ax2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cx2 := Nat.land (Nat.add cx1 dx2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bx1 cx2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bb := lrot bx2 64
  let cc := lrot cx2 128
  let dd := lrot dx2 192
  let ax2y1 := Nat.land (Nat.add (Nat.add ax2 bb) (gat w8 w10 w12 w14)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ddy1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dd ax2y1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ccy1 := Nat.land (Nat.add cc ddy1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bby1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bb ccy1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ax2y2 := Nat.land (Nat.add (Nat.add ax2y1 bby1) (gat w9 w11 w13 w15)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ddy2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor ddy1 ax2y2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ccy2 := Nat.land (Nat.add ccy1 ddy2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bby2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bby1 ccy2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  ⟨ax2y2, lrot bby2 192, lrot ccy2 128, lrot ddy2 64⟩

def roundsE (r : Swar.Rows) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  let r := roundE r.a r.b r.c r.d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let r := roundE r.a r.b r.c r.d w2 w6 w3 w10 w7 w0 w4 w13 w1 w11 w12 w5 w9 w14 w15 w8
  let r := roundE r.a r.b r.c r.d w3 w4 w10 w12 w13 w2 w7 w14 w6 w5 w9 w0 w11 w15 w8 w1
  let r := roundE r.a r.b r.c r.d w10 w7 w12 w9 w14 w3 w13 w15 w4 w0 w11 w2 w5 w8 w1 w6
  let r := roundE r.a r.b r.c r.d w12 w13 w9 w11 w15 w10 w14 w8 w7 w2 w5 w3 w0 w1 w6 w4
  let r := roundE r.a r.b r.c r.d w9 w14 w11 w5 w8 w12 w15 w1 w13 w3 w0 w10 w2 w6 w4 w7
  roundE r.a r.b r.c r.d w11 w15 w5 w0 w1 w9 w8 w6 w14 w10 w2 w12 w3 w4 w7 w13

def stepE (a b d blk : Nat) : Swar.Rows :=
  let r := roundsE ⟨a, b, 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667, d⟩
    (Swar.word blk 0) (Swar.word blk 1) (Swar.word blk 2) (Swar.word blk 3) (Swar.word blk 4) (Swar.word blk 5) (Swar.word blk 6) (Swar.word blk 7) (Swar.word blk 8) (Swar.word blk 9) (Swar.word blk 10) (Swar.word blk 11) (Swar.word blk 12) (Swar.word blk 13) (Swar.word blk 14) (Swar.word blk 15)
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩

def chunkE (root : Bool) (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := stepE 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667
    0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f (Nat.add d 0x1000000000000000000000000000000000000000000000000) v
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (stepE r.a r.b d (Nat.shiftRight v (Nat.mul 512 t)))) 14 1 r
  let dl := if root then Swar.gather 0 0 64 10 else Nat.add d 0x2000000000000000000000000000000000000000000000000
  let r := stepE r.a r.b dl (Nat.shiftRight v 7680)
  Wide.pack r.a r.b

/-- F: G as a function of six numbers (no input structure). -/
def gF (a b c d mx my : Nat) : Swar.Rows := Wide.g 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff ⟨a, b, c, d⟩ mx my
def roundF (r : Swar.Rows) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  let r := gF r.a r.b r.c r.d (gat w0 w2 w4 w6) (gat w1 w3 w5 w7)
  let r := gF r.a (lrot r.b 64) (lrot r.c 128) (lrot r.d 192) (gat w8 w10 w12 w14) (gat w9 w11 w13 w15)
  ⟨r.a, lrot r.b 192, lrot r.c 128, lrot r.d 64⟩
def roundsF (r : Swar.Rows) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  let r := roundF r w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let r := roundF r w2 w6 w3 w10 w7 w0 w4 w13 w1 w11 w12 w5 w9 w14 w15 w8
  let r := roundF r w3 w4 w10 w12 w13 w2 w7 w14 w6 w5 w9 w0 w11 w15 w8 w1
  let r := roundF r w10 w7 w12 w9 w14 w3 w13 w15 w4 w0 w11 w2 w5 w8 w1 w6
  let r := roundF r w12 w13 w9 w11 w15 w10 w14 w8 w7 w2 w5 w3 w0 w1 w6 w4
  let r := roundF r w9 w14 w11 w5 w8 w12 w15 w1 w13 w3 w0 w10 w2 w6 w4 w7
  roundF r w11 w15 w5 w0 w1 w9 w8 w6 w14 w10 w2 w12 w3 w4 w7 w13
def stepF (a b d blk : Nat) : Swar.Rows :=
  let r := roundsF ⟨a, b, 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667, d⟩
    (Swar.word blk 0) (Swar.word blk 1) (Swar.word blk 2) (Swar.word blk 3) (Swar.word blk 4) (Swar.word blk 5) (Swar.word blk 6) (Swar.word blk 7) (Swar.word blk 8) (Swar.word blk 9) (Swar.word blk 10) (Swar.word blk 11) (Swar.word blk 12) (Swar.word blk 13) (Swar.word blk 14) (Swar.word blk 15)
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩
def chunkF (root : Bool) (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := stepF 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667
    0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f (Nat.add d 0x1000000000000000000000000000000000000000000000000) v
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (stepF r.a r.b d (Nat.shiftRight v (Nat.mul 512 t)))) 14 1 r
  let dl := if root then Swar.gather 0 0 64 10 else Nat.add d 0x2000000000000000000000000000000000000000000000000
  let r := stepF r.a r.b dl (Nat.shiftRight v 7680)
  Wide.pack r.a r.b
end C1024

namespace C1024
open Silmaril.Crypto.Blake3
def roundG1 (a b c d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  let ax1 := Nat.land (Nat.add (Nat.add a b) (Nat.add w0 (Nat.shiftLeft (Nat.add w2 (Nat.shiftLeft (Nat.add w4 (Nat.shiftLeft w6 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d ax1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cx1 := Nat.land (Nat.add c dx1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b cx1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ax2 := Nat.land (Nat.add (Nat.add ax1 bx1) (Nat.add w1 (Nat.shiftLeft (Nat.add w3 (Nat.shiftLeft (Nat.add w5 (Nat.shiftLeft w7 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dx1 ax2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cx2 := Nat.land (Nat.add cx1 dx2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bx1 cx2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let br := (Nat.land (Nat.shiftRight (Nat.mul bx2 0x10000000000000000000000000000000000000000000000000000000000000001) 64) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let cr := (Nat.land (Nat.shiftRight (Nat.mul cx2 0x10000000000000000000000000000000000000000000000000000000000000001) 128) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let dr := (Nat.land (Nat.shiftRight (Nat.mul dx2 0x10000000000000000000000000000000000000000000000000000000000000001) 192) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let ax2y1 := Nat.land (Nat.add (Nat.add ax2 br) (Nat.add w8 (Nat.shiftLeft (Nat.add w10 (Nat.shiftLeft (Nat.add w12 (Nat.shiftLeft w14 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dry1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dr ax2y1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cry1 := Nat.land (Nat.add cr dry1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bry1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor br cry1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ax2y2 := Nat.land (Nat.add (Nat.add ax2y1 bry1) (Nat.add w9 (Nat.shiftLeft (Nat.add w11 (Nat.shiftLeft (Nat.add w13 (Nat.shiftLeft w15 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dry2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dry1 ax2y2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cry2 := Nat.land (Nat.add cry1 dry2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bry2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bry1 cry2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  ⟨ax2y2, (Nat.land (Nat.shiftRight (Nat.mul bry2 0x10000000000000000000000000000000000000000000000000000000000000001) 192) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff), (Nat.land (Nat.shiftRight (Nat.mul cry2 0x10000000000000000000000000000000000000000000000000000000000000001) 128) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff), (Nat.land (Nat.shiftRight (Nat.mul dry2 0x10000000000000000000000000000000000000000000000000000000000000001) 64) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)⟩
def roundsG1 (r : Swar.Rows) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  let r := roundG1 r.a r.b r.c r.d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let r := roundG1 r.a r.b r.c r.d w2 w6 w3 w10 w7 w0 w4 w13 w1 w11 w12 w5 w9 w14 w15 w8
  let r := roundG1 r.a r.b r.c r.d w3 w4 w10 w12 w13 w2 w7 w14 w6 w5 w9 w0 w11 w15 w8 w1
  let r := roundG1 r.a r.b r.c r.d w10 w7 w12 w9 w14 w3 w13 w15 w4 w0 w11 w2 w5 w8 w1 w6
  let r := roundG1 r.a r.b r.c r.d w12 w13 w9 w11 w15 w10 w14 w8 w7 w2 w5 w3 w0 w1 w6 w4
  let r := roundG1 r.a r.b r.c r.d w9 w14 w11 w5 w8 w12 w15 w1 w13 w3 w0 w10 w2 w6 w4 w7
  roundG1 r.a r.b r.c r.d w11 w15 w5 w0 w1 w9 w8 w6 w14 w10 w2 w12 w3 w4 w7 w13

def stepG1 (a b d blk : Nat) : Swar.Rows :=
  let r := roundsG1 ⟨a, b, 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667, d⟩
    (Swar.word blk 0) (Swar.word blk 1) (Swar.word blk 2) (Swar.word blk 3) (Swar.word blk 4) (Swar.word blk 5) (Swar.word blk 6) (Swar.word blk 7) (Swar.word blk 8) (Swar.word blk 9) (Swar.word blk 10) (Swar.word blk 11) (Swar.word blk 12) (Swar.word blk 13) (Swar.word blk 14) (Swar.word blk 15)
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩
def chunkG1 (root : Bool) (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := stepG1 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667
    0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f (Nat.add d 0x1000000000000000000000000000000000000000000000000) v
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (stepG1 r.a r.b d (Nat.shiftRight v (Nat.mul 512 t)))) 14 1 r
  let dl := if root then Swar.gather 0 0 64 10 else Nat.add d 0x2000000000000000000000000000000000000000000000000
  let r := stepG1 r.a r.b dl (Nat.shiftRight v 7680)
  Wide.pack r.a r.b
def roundG2 (a b c d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  let apx1 := Nat.land (Nat.add (Nat.add a b) (gat w0 w2 w4 w6)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dpx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d apx1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cpx1 := Nat.land (Nat.add c dpx1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bpx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b cpx1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let apx2 := Nat.land (Nat.add (Nat.add apx1 bpx1) (gat w1 w3 w5 w7)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dpx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dpx1 apx2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cpx2 := Nat.land (Nat.add cpx1 dpx2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bpx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bpx1 cpx2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bpr := (lrot bpx2 64)
  let cpr := (lrot cpx2 128)
  let dpr := (lrot dpx2 192)
  let apx2y1 := Nat.land (Nat.add (Nat.add apx2 bpr) (gat w8 w10 w12 w14)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dpry1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dpr apx2y1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cpry1 := Nat.land (Nat.add cpr dpry1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bpry1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bpr cpry1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let apx2y2 := Nat.land (Nat.add (Nat.add apx2y1 bpry1) (gat w9 w11 w13 w15)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dpry2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dpry1 apx2y2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cpry2 := Nat.land (Nat.add cpry1 dpry2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bpry2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bpry1 cpry2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let e := apx2y2
  let f := (lrot bpry2 192)
  let g := (lrot cpry2 128)
  let h := (lrot dpry2 64)
  let eqx1 := Nat.land (Nat.add (Nat.add e f) (gat w2 w3 w7 w4)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let hqx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor h eqx1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let gqx1 := Nat.land (Nat.add g hqx1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let fqx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor f gqx1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let eqx2 := Nat.land (Nat.add (Nat.add eqx1 fqx1) (gat w6 w10 w0 w13)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let hqx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor hqx1 eqx2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let gqx2 := Nat.land (Nat.add gqx1 hqx2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let fqx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor fqx1 gqx2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bqr := (lrot fqx2 64)
  let cqr := (lrot gqx2 128)
  let dqr := (lrot hqx2 192)
  let eqx2y1 := Nat.land (Nat.add (Nat.add eqx2 bqr) (gat w1 w12 w9 w15)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dqry1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dqr eqx2y1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cqry1 := Nat.land (Nat.add cqr dqry1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bqry1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bqr cqry1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let eqx2y2 := Nat.land (Nat.add (Nat.add eqx2y1 bqry1) (gat w11 w5 w14 w8)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dqry2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dqry1 eqx2y2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cqry2 := Nat.land (Nat.add cqry1 dqry2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bqry2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bqry1 cqry2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  ⟨eqx2y2, (lrot bqry2 192), (lrot cqry2 128), (lrot dqry2 64)⟩
def roundsG2 (r : Swar.Rows) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  let r := roundG2 r.a r.b r.c r.d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let r := roundG2 r.a r.b r.c r.d w3 w4 w10 w12 w13 w2 w7 w14 w6 w5 w9 w0 w11 w15 w8 w1
  let r := roundG2 r.a r.b r.c r.d w12 w13 w9 w11 w15 w10 w14 w8 w7 w2 w5 w3 w0 w1 w6 w4
  roundE r.a r.b r.c r.d w11 w15 w5 w0 w1 w9 w8 w6 w14 w10 w2 w12 w3 w4 w7 w13

def stepG2 (a b d blk : Nat) : Swar.Rows :=
  let r := roundsG2 ⟨a, b, 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667, d⟩
    (Swar.word blk 0) (Swar.word blk 1) (Swar.word blk 2) (Swar.word blk 3) (Swar.word blk 4) (Swar.word blk 5) (Swar.word blk 6) (Swar.word blk 7) (Swar.word blk 8) (Swar.word blk 9) (Swar.word blk 10) (Swar.word blk 11) (Swar.word blk 12) (Swar.word blk 13) (Swar.word blk 14) (Swar.word blk 15)
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩
def chunkG2 (root : Bool) (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := stepG2 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667
    0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f (Nat.add d 0x1000000000000000000000000000000000000000000000000) v
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (stepG2 r.a r.b d (Nat.shiftRight v (Nat.mul 512 t)))) 14 1 r
  let dl := if root then Swar.gather 0 0 64 10 else Nat.add d 0x2000000000000000000000000000000000000000000000000
  let r := stepG2 r.a r.b dl (Nat.shiftRight v 7680)
  Wide.pack r.a r.b
def roundG3 {α : Type} (a b c d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  let ax1 := Nat.land (Nat.add (Nat.add a b) (gat w0 w2 w4 w6)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d ax1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cx1 := Nat.land (Nat.add c dx1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b cx1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ax2 := Nat.land (Nat.add (Nat.add ax1 bx1) (gat w1 w3 w5 w7)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dx1 ax2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cx2 := Nat.land (Nat.add cx1 dx2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bx1 cx2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let br := (lrot bx2 64)
  let cr := (lrot cx2 128)
  let dr := (lrot dx2 192)
  let ax2y1 := Nat.land (Nat.add (Nat.add ax2 br) (gat w8 w10 w12 w14)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dry1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dr ax2y1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cry1 := Nat.land (Nat.add cr dry1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bry1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor br cry1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ax2y2 := Nat.land (Nat.add (Nat.add ax2y1 bry1) (gat w9 w11 w13 w15)) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dry2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dry1 ax2y2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cry2 := Nat.land (Nat.add cry1 dry2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bry2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bry1 cry2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  k ax2y2 (lrot bry2 192) (lrot cry2 128) (lrot dry2 64)
def roundsG3 (r : Swar.Rows) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  roundG3 r.a r.b r.c r.d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun a b c d =>
  roundG3 a b c d w2 w6 w3 w10 w7 w0 w4 w13 w1 w11 w12 w5 w9 w14 w15 w8 fun a b c d =>
  roundG3 a b c d w3 w4 w10 w12 w13 w2 w7 w14 w6 w5 w9 w0 w11 w15 w8 w1 fun a b c d =>
  roundG3 a b c d w10 w7 w12 w9 w14 w3 w13 w15 w4 w0 w11 w2 w5 w8 w1 w6 fun a b c d =>
  roundG3 a b c d w12 w13 w9 w11 w15 w10 w14 w8 w7 w2 w5 w3 w0 w1 w6 w4 fun a b c d =>
  roundG3 a b c d w9 w14 w11 w5 w8 w12 w15 w1 w13 w3 w0 w10 w2 w6 w4 w7 fun a b c d =>
  roundG3 a b c d w11 w15 w5 w0 w1 w9 w8 w6 w14 w10 w2 w12 w3 w4 w7 w13 fun a b c d =>
  ⟨a, b, c, d⟩

def stepG3 (a b d blk : Nat) : Swar.Rows :=
  let r := roundsG3 ⟨a, b, 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667, d⟩
    (Swar.word blk 0) (Swar.word blk 1) (Swar.word blk 2) (Swar.word blk 3) (Swar.word blk 4) (Swar.word blk 5) (Swar.word blk 6) (Swar.word blk 7) (Swar.word blk 8) (Swar.word blk 9) (Swar.word blk 10) (Swar.word blk 11) (Swar.word blk 12) (Swar.word blk 13) (Swar.word blk 14) (Swar.word blk 15)
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩
def chunkG3 (root : Bool) (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := stepG3 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667
    0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f (Nat.add d 0x1000000000000000000000000000000000000000000000000) v
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (stepG3 r.a r.b d (Nat.shiftRight v (Nat.mul 512 t)))) 14 1 r
  let dl := if root then Swar.gather 0 0 64 10 else Nat.add d 0x2000000000000000000000000000000000000000000000000
  let r := stepG3 r.a r.b dl (Nat.shiftRight v 7680)
  Wide.pack r.a r.b
end C1024

namespace C1024
open Silmaril.Crypto.Blake3
def roundG4 {α : Type} (a b c d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  let ax1 := Nat.land (Nat.add (Nat.add a b) (Nat.add w0 (Nat.shiftLeft (Nat.add w2 (Nat.shiftLeft (Nat.add w4 (Nat.shiftLeft w6 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor d ax1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cx1 := Nat.land (Nat.add c dx1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bx1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor b cx1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ax2 := Nat.land (Nat.add (Nat.add ax1 bx1) (Nat.add w1 (Nat.shiftLeft (Nat.add w3 (Nat.shiftLeft (Nat.add w5 (Nat.shiftLeft w7 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dx1 ax2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cx2 := Nat.land (Nat.add cx1 dx2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bx2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bx1 cx2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let br := (Nat.land (Nat.shiftRight (Nat.mul bx2 0x10000000000000000000000000000000000000000000000000000000000000001) 64) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let cr := (Nat.land (Nat.shiftRight (Nat.mul cx2 0x10000000000000000000000000000000000000000000000000000000000000001) 128) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let dr := (Nat.land (Nat.shiftRight (Nat.mul dx2 0x10000000000000000000000000000000000000000000000000000000000000001) 192) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  let ax2y1 := Nat.land (Nat.add (Nat.add ax2 br) (Nat.add w8 (Nat.shiftLeft (Nat.add w10 (Nat.shiftLeft (Nat.add w12 (Nat.shiftLeft w14 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dry1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dr ax2y1) 4294967297) 16) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cry1 := Nat.land (Nat.add cr dry1) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bry1 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor br cry1) 4294967297) 12) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let ax2y2 := Nat.land (Nat.add (Nat.add ax2y1 bry1) (Nat.add w9 (Nat.shiftLeft (Nat.add w11 (Nat.shiftLeft (Nat.add w13 (Nat.shiftLeft w15 64)) 64)) 64))) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let dry2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor dry1 ax2y2) 4294967297) 8) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let cry2 := Nat.land (Nat.add cry1 dry2) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  let bry2 := Nat.land (Nat.shiftRight (Nat.mul (Nat.xor bry1 cry2) 4294967297) 7) 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
  k ax2y2 (Nat.land (Nat.shiftRight (Nat.mul bry2 0x10000000000000000000000000000000000000000000000000000000000000001) 192) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.land (Nat.shiftRight (Nat.mul cry2 0x10000000000000000000000000000000000000000000000000000000000000001) 128) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.land (Nat.shiftRight (Nat.mul dry2 0x10000000000000000000000000000000000000000000000000000000000000001) 64) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
def roundsG4 (r : Swar.Rows) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : Nat) : Swar.Rows :=
  roundG4 r.a r.b r.c r.d w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 fun a b c d =>
  roundG4 a b c d w2 w6 w3 w10 w7 w0 w4 w13 w1 w11 w12 w5 w9 w14 w15 w8 fun a b c d =>
  roundG4 a b c d w3 w4 w10 w12 w13 w2 w7 w14 w6 w5 w9 w0 w11 w15 w8 w1 fun a b c d =>
  roundG4 a b c d w10 w7 w12 w9 w14 w3 w13 w15 w4 w0 w11 w2 w5 w8 w1 w6 fun a b c d =>
  roundG4 a b c d w12 w13 w9 w11 w15 w10 w14 w8 w7 w2 w5 w3 w0 w1 w6 w4 fun a b c d =>
  roundG4 a b c d w9 w14 w11 w5 w8 w12 w15 w1 w13 w3 w0 w10 w2 w6 w4 w7 fun a b c d =>
  roundG4 a b c d w11 w15 w5 w0 w1 w9 w8 w6 w14 w10 w2 w12 w3 w4 w7 w13 fun a b c d =>
  ⟨a, b, c, d⟩
def stepG4 (a b d blk : Nat) : Swar.Rows :=
  let r := roundsG4 ⟨a, b, 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667, d⟩
    (Swar.word blk 0) (Swar.word blk 1) (Swar.word blk 2) (Swar.word blk 3) (Swar.word blk 4) (Swar.word blk 5) (Swar.word blk 6) (Swar.word blk 7) (Swar.word blk 8) (Swar.word blk 9) (Swar.word blk 10) (Swar.word blk 11) (Swar.word blk 12) (Swar.word blk 13) (Swar.word blk 14) (Swar.word blk 15)
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩
def chunkG4 (root : Bool) (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := stepG4 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667
    0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f (Nat.add d 0x1000000000000000000000000000000000000000000000000) v
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (stepG4 r.a r.b d (Nat.shiftRight v (Nat.mul 512 t)))) 14 1 r
  let dl := if root then Swar.gather 0 0 64 10 else Nat.add d 0x2000000000000000000000000000000000000000000000000
  let r := stepG4 r.a r.b dl (Nat.shiftRight v 7680)
  Wide.pack r.a r.b
def stepG5 (a b d blk : Nat) : Swar.Rows :=
  let r := C1024.roundsG1 ⟨a, b, 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667, d⟩
    (Nat.land (Nat.shiftRight blk 0) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 32) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 64) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 96) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 128) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 160) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 192) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 224) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 256) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 288) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 320) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 352) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 384) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 416) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 448) 0xFFFFFFFF) (Nat.land (Nat.shiftRight blk 480) 0xFFFFFFFF)
  ⟨Nat.xor r.a r.c, Nat.xor r.b r.d, 0, 0⟩
def chunkG5 (root : Bool) (idx v : Nat) : Nat :=
  let d := Swar.gather (Swar.word idx 0) (Swar.word idx 1) 64 0
  let r := stepG5 0xa54ff53a000000003c6ef37200000000bb67ae85000000006a09e667
    0x5be0cd19000000001f83d9ab000000009b05688c00000000510e527f (Nat.add d 0x1000000000000000000000000000000000000000000000000) v
  let r := Nat.rec (motive := fun _ => Nat → Swar.Rows → Swar.Rows) (fun _ r => r)
    (fun _ ih t r => ih (Nat.succ t) (stepG5 r.a r.b d (Nat.shiftRight v (Nat.mul 512 t)))) 14 1 r
  let dl := if root then Swar.gather 0 0 64 10 else Nat.add d 0x2000000000000000000000000000000000000000000000000
  let r := stepG5 r.a r.b dl (Nat.shiftRight v 7680)
  Wide.pack r.a r.b
end C1024
