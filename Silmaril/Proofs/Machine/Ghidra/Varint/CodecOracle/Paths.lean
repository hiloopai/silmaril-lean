module

public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Defs

namespace Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs

set_option maxRecDepth 8192 in
public theorem fetch :
    checks image 192 put1.rows ∧ checks image 192 put2.rows ∧
    checks image 272 get1.rows ∧ checks image 272 get2.rows := by
  rw [image_eq]
  decide

public theorem slot (v : Nat) :
    groups (put1.rows.drop 4) v = [pop] ∧ groups (put2.rows.drop 11) v = [pop] ∧
    groups (get1.rows.drop 7) v = [pop] ∧ groups (get2.rows.drop 15) v = [pop] :=
  ⟨rfl, rfl, rfl, rfl⟩

public theorem put_one (v : Nat) (h : v < 128) :
    groups put1.rows.dropLast v = [[⟨.write, 16, v⟩]] := by
  change [[Access.mk .write 16 (v / 1 % 128 + 0)]] = _
  simp [Nat.mod_eq_of_lt h]

public theorem put_two (v : Nat) (h : v < 16384) :
    groups put2.rows.dropLast v =
      [[⟨.write, 17, v % 128⟩], [⟨.write, 16, 128 + v / 128⟩]] := by
  change [[Access.mk .write 17 (v / 1 % 128 + 0)],
    [Access.mk .write 16 (v / 128 % 128 + 128)]] = _
  simp [show v / 128 % 128 + 128 = 128 + v / 128 by omega]

@[expose] public def wordBytes (lo hi : Nat) : List Byte :=
  [⟨.write, 32, lo⟩, ⟨.write, 33, hi⟩, ⟨.write, 34, 0⟩, ⟨.write, 35, 0⟩,
   ⟨.write, 36, 0⟩, ⟨.write, 37, 0⟩, ⟨.write, 38, 0⟩, ⟨.write, 39, 0⟩]

public theorem word (v : Nat) (h : v < 16384) :
    scatter .write 32 8 v = wordBytes (v % 256) (v / 256) := by
  unfold scatter wordBytes
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp
  omega

public theorem get_one (v : Nat) (h : v < 128) :
    groups get1.rows.dropLast v = [[⟨.read, 16, v⟩], scatter .write 32 8 v] := by
  rw [word v (by omega)]
  change [[Access.mk .read 16 (v / 1 % 128 + 0)], wordBytes (v / 1 % 128 + 0) 0] = _
  simp [Nat.mod_eq_of_lt h, show v % 256 = v by omega, show v / 256 = 0 by omega]

public theorem get_two (v : Nat) (h : v < 16384) :
    groups get2.rows.dropLast v =
      [[⟨.read, 16, 128 + v / 128⟩], [⟨.read, 17, v % 128⟩], scatter .write 32 8 v] := by
  rw [word v h]
  change [[Access.mk .read 16 (v / 128 % 128 + 128)], [Access.mk .read 17 (v / 1 % 128 + 0)],
    wordBytes (v / 1 % 256 + 0) (v / 256 % 64 + 0)] = _
  simp [show v / 128 % 128 + 128 = 128 + v / 128 by omega,
    show v / 256 % 64 = v / 256 by omega]

end Silmaril.Machine.Ghidra.Varint.CodecOracle.Proofs
