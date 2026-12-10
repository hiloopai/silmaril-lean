module

public import Silmaril.X86.Intrinsics.AES.Defs
import Silmaril.X86.Datatype.Packed.Thms
import Silmaril.Proofs.X86.Intrinsics.AES.Inverse
import Silmaril.Proofs.X86.Intrinsics.AES.Columns

public section

namespace Silmaril.X86.Intrinsics.AES

@[simp] theorem read_write (s : State) : read (write s) = s :=
  bytes.toBytes_ofBytes .little s

@[simp] theorem write_read (x : Block) : write (read x) = x :=
  bytes.ofBytes_toBytes .little x

theorem subByte_inverse (inv : Bool) (x : UInt8) : subByte (!inv) (subByte inv x) = x :=
  Proofs.X86.Intrinsics.AES.subByte_inverse inv x

/-- Projects all four register operations to the byte-state specification. -/
@[simp] theorem read_round (inv last : Bool) (x key : Block) :
    read (round inv last x key) = roundSpec inv last (read x) (read key) :=
  read_write _

@[simp] theorem read_imc (key : Block) : read (aesimc key) = mix true (read key) :=
  read_write _

/-- Undo a last round by first removing its key, then applying the opposite
last round with a zero key. No assumption about key expansion is needed. -/
theorem last_inverse (inv : Bool) (x k : Block) :
    round (!inv) true (write (addKey (read (round inv true x k)) (read k)))
      (write (fun _ => 0)) = x := by
  rw [← write_read (round (!inv) true _ _)]
  simp [Proofs.X86.Intrinsics.AES.last_inverse]

theorem mix_addKey (inv : Bool) (s k : State) :
    mix inv (addKey s k) = addKey (mix inv s) (mix inv k) :=
  Proofs.X86.Intrinsics.AES.mix_addKey inv s k

theorem mix_inverse (inv : Bool) (s : State) : mix (!inv) (mix inv s) = s :=
  Proofs.X86.Intrinsics.AES.mix_inverse inv s

/-- Moving inverse mixing past the key XOR turns equivalent inverse decryption
into the ordinary FIPS inverse round with the original key. -/
theorem aesdec_imc (x k : Block) : aesdec x (aesimc k) = aesimc (aesdeclast x k) := by
  rw [← write_read (aesdec x _), ← write_read (aesimc (aesdeclast x k))]
  simp [aesdec, aesdeclast, roundSpec, mix_addKey]

/-- Undo either middle round by removing the key, undoing the column matrix,
then inverting substitution and the row permutation. -/
theorem middle_inverse (inv : Bool) (x k : Block) :
    round (!inv) true (write (mix (!inv) (addKey (read (round inv false x k)) (read k))))
      (write (fun _ => 0)) = x := by
  rw [← write_read (round (!inv) true _ _)]
  simp [Proofs.X86.Intrinsics.AES.middle_inverse]

theorem keygen_byte (x : Block) (rc : UInt8) (i : Fin 16) :
    read (aeskeygenassist x rc) i =
      subByte false (read x (Fin.ofNat 16
        (8 * (i.val / 8) + 4 + (i.val + i.val / 4 % 2) % 4))) ^^^
        (if i.val % 8 = 4 then rc else 0) := by
  rw [aeskeygenassist, read_write]

/-- Neither even input word contributes to the assist. -/
theorem keygen_frame (x y : Block) (rc : UInt8)
    (h : ∀ i : Fin 16, i.val / 4 % 2 = 1 → read x i = read y i) :
    aeskeygenassist x rc = aeskeygenassist y rc := by
  unfold aeskeygenassist
  congr 1; funext i; dsimp
  rw [h _ (by simp only [Fin.val_ofNat]; omega)]

@[simp] theorem wide_block {n : Nat} (p : Datatype.Packed n 128) (inv last : Bool)
    (x k : BitVec n) (i : p.Index) :
    p.get (wide p inv last x k) i = round inv last (p.get x i) (p.get k i) :=
  p.get_pack _ _

theorem wide_frame {n : Nat} (p : Datatype.Packed n 128) (inv last : Bool)
    (x k : BitVec n) (i j : p.Index) (h : i ≠ j) (y l : Block) :
    p.get (wide p inv last (p.put x i y) (p.put k i l)) j =
      p.get (wide p inv last x k) j := by
  simp only [wide_block, p.get_put_ne _ h]

end Silmaril.X86.Intrinsics.AES
