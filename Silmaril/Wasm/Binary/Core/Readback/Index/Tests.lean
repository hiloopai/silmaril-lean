module

public import Silmaril.Wasm.Binary.Core.Readback.IndexThms
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Wasm.Binaryen.Exe.EncodeBaseSound
meta import Silmaril.Wasm.Binary.Core.Decode
meta import Silmaril.Wasm.Binaryen.Exe.EncodeBase

namespace Silmaril.Wasm.Binary.Core.Decode.IndexTests

open Binaryen.Exe

/-- Includes padded, nonnegative s33s at any cursor and with any suffix. -/
public theorem signed {k} (x : Idx k) {bs rest : Bytes} {c : Cursor}
    (h : S33 bs x.toNat) (hp : c.pos ≤ c.bytes.size) (hr : c.rest = bs ++ rest) :
    readIdx.run c = .ok (x, { c with pos := c.pos + bs.length }) :=
  (run_prefix_iff readIdx_sound readIdx_complete hp hr).mpr (S33.u32 h)

/-- A non-section client. Core writes br_table labels as unsigned indices,
in order, with a separate default after the vector. Repetitions are legal. -/
public theorem brTable (xs : List LabelIdx) (d : LabelIdx) (h : xs.length < 2 ^ 32) :
    let v := encU xs.length ++ xs.flatMap encIdx
    let bs := [0x0e] ++ v ++ encIdx d ++ [0x0b]
    encExpr [.brTable xs d] = .ok bs ∧ ReadsBack readExpr bs [.brTable xs d] := by
  have items (ys : List LabelIdx) :
      encList (fun x => .ok (encIdx x)) ys = .ok (ys.flatMap encIdx) := by
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [encList, ih, List.flatMap_cons, pure, Except.pure, bind, Except.bind]
  have hv : Vec Index (encU xs.length ++ xs.flatMap encIdx) xs :=
    Vec.of_forall₂ (encU_sound h) (fun x y (e : x = y) => e ▸ encIdx_sound x) (List.forall₂_refl xs)
  constructor
  · simp only [encExpr, encInstrs, encInstr, encVec, encU32, h, ↓reduceIte, items,
      bind, Except.bind, pure, Except.pure, List.append_nil]
  · have hi := Instr.brTable (F := .all) hv (encIdx_sound d)
    simpa using readExpr_complete (Expr.mk (Instrs.cons hi .nil))

private meta def takeIndex (bs : Bytes) : Option (Nat × Nat) := do
  let (x, c) ← ((readIdx (k := .func)).run ⟨⟨(0xff :: bs).toArray⟩, 1⟩).toOption
  return (x.toNat, c.pos - 1)

-- Index 64 first occurs in an ordered family of 65. Each form
-- stops before the trailing byte, which is outside the index.
#guard takeIndex (encU 63 ++ [99]) == some (63, 1)
#guard takeIndex (encU 64 ++ [99]) == some (64, 1)
#guard takeIndex (encS 64 ++ [99]) == some (64, 2)
#guard takeIndex [0xc0, 0x80, 0x80, 0x80, 0, 99] == some (64, 5)
#guard takeIndex (encU (2 ^ 32 - 1)) == some (2 ^ 32 - 1, 5)
#guard (takeIndex [0x80]).isNone
#guard (takeIndex [0x80, 0x80, 0x80, 0x80, 0x10]).isNone
#guard (takeIndex [0x80, 0x80, 0x80, 0x80, 0x80, 0]).isNone

private meta def labels (bs : Bytes) : Option (List Nat × Nat) := do
  let (xs, c) ← ((readVec (readIdx (k := .label))).run ⟨⟨bs.toArray⟩, 0⟩).toOption
  return (xs.map Idx.toNat, c.pos)

-- Padded count, mixed widths, repeated label, unconsumed default.
#guard labels [0x83, 0, 0x40, 0, 0xc0, 0, 1] == some ([64, 0, 64], 6)
#guard labels [0, 1] == some ([], 1)
#guard (labels [2, 1]).isNone

end Silmaril.Wasm.Binary.Core.Decode.IndexTests
