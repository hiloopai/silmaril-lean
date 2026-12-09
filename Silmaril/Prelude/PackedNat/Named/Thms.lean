module

public import Silmaril.Prelude.PackedNat.Named.Defs
public import Silmaril.Prelude.PackedNat.Bytes.Thms

/-! # Named fixed-width numbers: theorems

For each named width `W` (half `H = W/2`, `B = W/8` bytes):
- **Executable forms.** `lowHalf_val_eq` (`&&& mask H`) and `highHalf_val_eq` (`>>> H`).
- **Symbolic forms.** `val_lowHalf` (`% 2 ^ H`), `val_highHalf` (`/ 2 ^ H`) and
  `val_ofHalves` (`lo + 2 ^ H * hi`).
- **Inverses.** `lowHalf_ofHalves`, `highHalf_ofHalves`, `ofHalves_lowHalf_highHalf` and
  `halves_injective`.
- **Zero.** `ofHalves_zero`, `lowHalf_zero` and `highHalf_zero`.
- **Exclusive or.** `ofHalves_xor`, `lowHalf_xor` and `highHalf_xor`.
- **Bytes.**
  - `getByte_ofHalves`: bytes `< B/2` come from `lo`, the rest from `hi`.
  - `getByte_lowHalf`, `getByte_highHalf` and `toListLE_ofHalves` (byte lists concatenate).
  - `length_toListLE = B`.
  - `setByte_ofHalves_low` and `setByte_ofHalves_high`.

Every proof is one generic `PackedNat` law at numeral widths.
-/

@[expose] public section

namespace Silmaril

/-! ## `Packed128` -/

theorem Packed128.lowHalf_val_eq (x : Packed128) :
    x.lowHalf.val = Nat.land x.val (PackedNat.mask 64) := by
  show (PackedNat.low 64 64 x).val = _; rfl

theorem Packed128.highHalf_val_eq (x : Packed128) :
    x.highHalf.val = Nat.shiftRight x.val 64 := by
  show (PackedNat.high 64 64 x).val = _; rfl

theorem Packed128.val_lowHalf (x : Packed128) : x.lowHalf.val = x.val % 2 ^ 64 :=
  PackedNat.val_low 64 64 x

theorem Packed128.val_highHalf (x : Packed128) : x.highHalf.val = x.val / 2 ^ 64 :=
  PackedNat.val_high 64 64 x

theorem Packed128.val_ofHalves (lo hi : PackedNat 64) :
    (Packed128.ofHalves lo hi).val = lo.val + 2 ^ 64 * hi.val :=
  PackedNat.val_join lo hi

@[simp] theorem Packed128.lowHalf_ofHalves (lo hi : PackedNat 64) :
    (Packed128.ofHalves lo hi).lowHalf = lo :=
  PackedNat.low_join lo hi

@[simp] theorem Packed128.highHalf_ofHalves (lo hi : PackedNat 64) :
    (Packed128.ofHalves lo hi).highHalf = hi :=
  PackedNat.high_join lo hi

@[simp] theorem Packed128.ofHalves_lowHalf_highHalf (x : Packed128) :
    Packed128.ofHalves x.lowHalf x.highHalf = x :=
  PackedNat.join_low_high 64 64 x

theorem Packed128.halves_injective {x y : Packed128} (e : x.halves = y.halves) : x = y := by
  rw [← Packed128.ofHalves_lowHalf_highHalf x, ← Packed128.ofHalves_lowHalf_highHalf y]
  exact congrArg (fun p => Packed128.ofHalves p.1 p.2) e

@[simp] theorem Packed128.ofHalves_zero : Packed128.ofHalves 0 0 = 0 := PackedNat.join_zero_zero

@[simp] theorem Packed128.lowHalf_zero : (0 : Packed128).lowHalf = 0 :=
  PackedNat.low_zero 64 64

@[simp] theorem Packed128.highHalf_zero : (0 : Packed128).highHalf = 0 :=
  PackedNat.high_zero 64 64

theorem Packed128.ofHalves_xor (a c b d : PackedNat 64) :
    Packed128.ofHalves a b ^^^ Packed128.ofHalves c d =
      Packed128.ofHalves (a ^^^ c) (b ^^^ d) :=
  PackedNat.join_xor a c b d

theorem Packed128.lowHalf_xor (x y : Packed128) :
    (x ^^^ y).lowHalf = x.lowHalf ^^^ y.lowHalf :=
  PackedNat.low_xor 64 64 x y

theorem Packed128.highHalf_xor (x y : Packed128) :
    (x ^^^ y).highHalf = x.highHalf ^^^ y.highHalf :=
  PackedNat.high_xor 64 64 x y

theorem Packed128.getByte_ofHalves (lo hi : PackedNat 64) (i : Nat) :
    (Packed128.ofHalves lo hi).getByte i =
      if i < 8 then lo.getByte i else hi.getByte (i - 8) :=
  PackedNat.getByte_join lo hi (by decide) i

theorem Packed128.getByte_lowHalf (x : Packed128) {i : Nat} (hi : i < 8) :
    x.lowHalf.getByte i = x.getByte i :=
  PackedNat.getByte_low 64 64 x (by decide) hi

theorem Packed128.getByte_highHalf (x : Packed128) (i : Nat) :
    x.highHalf.getByte i = x.getByte (8 + i) :=
  PackedNat.getByte_high 64 64 x (by decide) i

theorem Packed128.length_toListLE (x : Packed128) : x.toListLE.length = 16 :=
  PackedNat.length_toListLE x

theorem Packed128.toListLE_ofHalves (lo hi : PackedNat 64) :
    (Packed128.ofHalves lo hi).toListLE = lo.toListLE ++ hi.toListLE :=
  PackedNat.toListLE_join lo hi (by decide) (by decide)

theorem Packed128.setByte_ofHalves_low (lo hi : PackedNat 64) (i : Fin 16) (h : i.val < 8)
    (v : UInt8) :
    (Packed128.ofHalves lo hi).setByte i v =
      Packed128.ofHalves (lo.setByte ⟨i.val, h⟩ v) hi :=
  PackedNat.setByte_join_low lo hi (by decide) i h v

theorem Packed128.setByte_ofHalves_high (lo hi : PackedNat 64) (i : Fin 16) (h : 8 ≤ i.val)
    (v : UInt8) :
    (Packed128.ofHalves lo hi).setByte i v =
      Packed128.ofHalves lo (hi.setByte ⟨i.val - 8, by omega⟩ v) :=
  PackedNat.setByte_join_high lo hi (by decide) i h v

/-! ## `Packed256` -/

theorem Packed256.lowHalf_val_eq (x : Packed256) :
    x.lowHalf.val = Nat.land x.val (PackedNat.mask 128) := by
  show (PackedNat.low 128 128 x).val = _; rfl

theorem Packed256.highHalf_val_eq (x : Packed256) :
    x.highHalf.val = Nat.shiftRight x.val 128 := by
  show (PackedNat.high 128 128 x).val = _; rfl

theorem Packed256.val_lowHalf (x : Packed256) : x.lowHalf.val = x.val % 2 ^ 128 :=
  PackedNat.val_low 128 128 x

theorem Packed256.val_highHalf (x : Packed256) : x.highHalf.val = x.val / 2 ^ 128 :=
  PackedNat.val_high 128 128 x

theorem Packed256.val_ofHalves (lo hi : Packed128) :
    (Packed256.ofHalves lo hi).val = lo.val + 2 ^ 128 * hi.val :=
  PackedNat.val_join lo hi

@[simp] theorem Packed256.lowHalf_ofHalves (lo hi : Packed128) :
    (Packed256.ofHalves lo hi).lowHalf = lo :=
  PackedNat.low_join lo hi

@[simp] theorem Packed256.highHalf_ofHalves (lo hi : Packed128) :
    (Packed256.ofHalves lo hi).highHalf = hi :=
  PackedNat.high_join lo hi

@[simp] theorem Packed256.ofHalves_lowHalf_highHalf (x : Packed256) :
    Packed256.ofHalves x.lowHalf x.highHalf = x :=
  PackedNat.join_low_high 128 128 x

theorem Packed256.halves_injective {x y : Packed256} (e : x.halves = y.halves) : x = y := by
  rw [← Packed256.ofHalves_lowHalf_highHalf x, ← Packed256.ofHalves_lowHalf_highHalf y]
  exact congrArg (fun p => Packed256.ofHalves p.1 p.2) e

@[simp] theorem Packed256.ofHalves_zero : Packed256.ofHalves 0 0 = 0 := PackedNat.join_zero_zero

@[simp] theorem Packed256.lowHalf_zero : (0 : Packed256).lowHalf = 0 :=
  PackedNat.low_zero 128 128

@[simp] theorem Packed256.highHalf_zero : (0 : Packed256).highHalf = 0 :=
  PackedNat.high_zero 128 128

theorem Packed256.ofHalves_xor (a c b d : Packed128) :
    Packed256.ofHalves a b ^^^ Packed256.ofHalves c d =
      Packed256.ofHalves (a ^^^ c) (b ^^^ d) :=
  PackedNat.join_xor a c b d

theorem Packed256.lowHalf_xor (x y : Packed256) :
    (x ^^^ y).lowHalf = x.lowHalf ^^^ y.lowHalf :=
  PackedNat.low_xor 128 128 x y

theorem Packed256.highHalf_xor (x y : Packed256) :
    (x ^^^ y).highHalf = x.highHalf ^^^ y.highHalf :=
  PackedNat.high_xor 128 128 x y

theorem Packed256.getByte_ofHalves (lo hi : Packed128) (i : Nat) :
    (Packed256.ofHalves lo hi).getByte i =
      if i < 16 then lo.getByte i else hi.getByte (i - 16) :=
  PackedNat.getByte_join lo hi (by decide) i

theorem Packed256.getByte_lowHalf (x : Packed256) {i : Nat} (hi : i < 16) :
    x.lowHalf.getByte i = x.getByte i :=
  PackedNat.getByte_low 128 128 x (by decide) hi

theorem Packed256.getByte_highHalf (x : Packed256) (i : Nat) :
    x.highHalf.getByte i = x.getByte (16 + i) :=
  PackedNat.getByte_high 128 128 x (by decide) i

theorem Packed256.length_toListLE (x : Packed256) : x.toListLE.length = 32 :=
  PackedNat.length_toListLE x

theorem Packed256.toListLE_ofHalves (lo hi : Packed128) :
    (Packed256.ofHalves lo hi).toListLE = lo.toListLE ++ hi.toListLE :=
  PackedNat.toListLE_join lo hi (by decide) (by decide)

theorem Packed256.setByte_ofHalves_low (lo hi : Packed128) (i : Fin 32) (h : i.val < 16)
    (v : UInt8) :
    (Packed256.ofHalves lo hi).setByte i v =
      Packed256.ofHalves (lo.setByte ⟨i.val, h⟩ v) hi :=
  PackedNat.setByte_join_low lo hi (by decide) i h v

theorem Packed256.setByte_ofHalves_high (lo hi : Packed128) (i : Fin 32) (h : 16 ≤ i.val)
    (v : UInt8) :
    (Packed256.ofHalves lo hi).setByte i v =
      Packed256.ofHalves lo (hi.setByte ⟨i.val - 16, by omega⟩ v) :=
  PackedNat.setByte_join_high lo hi (by decide) i h v

/-! ## `Packed512` -/

theorem Packed512.lowHalf_val_eq (x : Packed512) :
    x.lowHalf.val = Nat.land x.val (PackedNat.mask 256) := by
  show (PackedNat.low 256 256 x).val = _; rfl

theorem Packed512.highHalf_val_eq (x : Packed512) :
    x.highHalf.val = Nat.shiftRight x.val 256 := by
  show (PackedNat.high 256 256 x).val = _; rfl

theorem Packed512.val_lowHalf (x : Packed512) : x.lowHalf.val = x.val % 2 ^ 256 :=
  PackedNat.val_low 256 256 x

theorem Packed512.val_highHalf (x : Packed512) : x.highHalf.val = x.val / 2 ^ 256 :=
  PackedNat.val_high 256 256 x

theorem Packed512.val_ofHalves (lo hi : Packed256) :
    (Packed512.ofHalves lo hi).val = lo.val + 2 ^ 256 * hi.val :=
  PackedNat.val_join lo hi

@[simp] theorem Packed512.lowHalf_ofHalves (lo hi : Packed256) :
    (Packed512.ofHalves lo hi).lowHalf = lo :=
  PackedNat.low_join lo hi

@[simp] theorem Packed512.highHalf_ofHalves (lo hi : Packed256) :
    (Packed512.ofHalves lo hi).highHalf = hi :=
  PackedNat.high_join lo hi

@[simp] theorem Packed512.ofHalves_lowHalf_highHalf (x : Packed512) :
    Packed512.ofHalves x.lowHalf x.highHalf = x :=
  PackedNat.join_low_high 256 256 x

theorem Packed512.halves_injective {x y : Packed512} (e : x.halves = y.halves) : x = y := by
  rw [← Packed512.ofHalves_lowHalf_highHalf x, ← Packed512.ofHalves_lowHalf_highHalf y]
  exact congrArg (fun p => Packed512.ofHalves p.1 p.2) e

@[simp] theorem Packed512.ofHalves_zero : Packed512.ofHalves 0 0 = 0 := PackedNat.join_zero_zero

@[simp] theorem Packed512.lowHalf_zero : (0 : Packed512).lowHalf = 0 :=
  PackedNat.low_zero 256 256

@[simp] theorem Packed512.highHalf_zero : (0 : Packed512).highHalf = 0 :=
  PackedNat.high_zero 256 256

theorem Packed512.ofHalves_xor (a c b d : Packed256) :
    Packed512.ofHalves a b ^^^ Packed512.ofHalves c d =
      Packed512.ofHalves (a ^^^ c) (b ^^^ d) :=
  PackedNat.join_xor a c b d

theorem Packed512.lowHalf_xor (x y : Packed512) :
    (x ^^^ y).lowHalf = x.lowHalf ^^^ y.lowHalf :=
  PackedNat.low_xor 256 256 x y

theorem Packed512.highHalf_xor (x y : Packed512) :
    (x ^^^ y).highHalf = x.highHalf ^^^ y.highHalf :=
  PackedNat.high_xor 256 256 x y

theorem Packed512.getByte_ofHalves (lo hi : Packed256) (i : Nat) :
    (Packed512.ofHalves lo hi).getByte i =
      if i < 32 then lo.getByte i else hi.getByte (i - 32) :=
  PackedNat.getByte_join lo hi (by decide) i

theorem Packed512.getByte_lowHalf (x : Packed512) {i : Nat} (hi : i < 32) :
    x.lowHalf.getByte i = x.getByte i :=
  PackedNat.getByte_low 256 256 x (by decide) hi

theorem Packed512.getByte_highHalf (x : Packed512) (i : Nat) :
    x.highHalf.getByte i = x.getByte (32 + i) :=
  PackedNat.getByte_high 256 256 x (by decide) i

theorem Packed512.length_toListLE (x : Packed512) : x.toListLE.length = 64 :=
  PackedNat.length_toListLE x

theorem Packed512.toListLE_ofHalves (lo hi : Packed256) :
    (Packed512.ofHalves lo hi).toListLE = lo.toListLE ++ hi.toListLE :=
  PackedNat.toListLE_join lo hi (by decide) (by decide)

theorem Packed512.setByte_ofHalves_low (lo hi : Packed256) (i : Fin 64) (h : i.val < 32)
    (v : UInt8) :
    (Packed512.ofHalves lo hi).setByte i v =
      Packed512.ofHalves (lo.setByte ⟨i.val, h⟩ v) hi :=
  PackedNat.setByte_join_low lo hi (by decide) i h v

theorem Packed512.setByte_ofHalves_high (lo hi : Packed256) (i : Fin 64) (h : 32 ≤ i.val)
    (v : UInt8) :
    (Packed512.ofHalves lo hi).setByte i v =
      Packed512.ofHalves lo (hi.setByte ⟨i.val - 32, by omega⟩ v) :=
  PackedNat.setByte_join_high lo hi (by decide) i h v

/-! ## `Packed1024` -/

theorem Packed1024.lowHalf_val_eq (x : Packed1024) :
    x.lowHalf.val = Nat.land x.val (PackedNat.mask 512) := by
  show (PackedNat.low 512 512 x).val = _; rfl

theorem Packed1024.highHalf_val_eq (x : Packed1024) :
    x.highHalf.val = Nat.shiftRight x.val 512 := by
  show (PackedNat.high 512 512 x).val = _; rfl

theorem Packed1024.val_lowHalf (x : Packed1024) : x.lowHalf.val = x.val % 2 ^ 512 :=
  PackedNat.val_low 512 512 x

theorem Packed1024.val_highHalf (x : Packed1024) : x.highHalf.val = x.val / 2 ^ 512 :=
  PackedNat.val_high 512 512 x

theorem Packed1024.val_ofHalves (lo hi : Packed512) :
    (Packed1024.ofHalves lo hi).val = lo.val + 2 ^ 512 * hi.val :=
  PackedNat.val_join lo hi

@[simp] theorem Packed1024.lowHalf_ofHalves (lo hi : Packed512) :
    (Packed1024.ofHalves lo hi).lowHalf = lo :=
  PackedNat.low_join lo hi

@[simp] theorem Packed1024.highHalf_ofHalves (lo hi : Packed512) :
    (Packed1024.ofHalves lo hi).highHalf = hi :=
  PackedNat.high_join lo hi

@[simp] theorem Packed1024.ofHalves_lowHalf_highHalf (x : Packed1024) :
    Packed1024.ofHalves x.lowHalf x.highHalf = x :=
  PackedNat.join_low_high 512 512 x

theorem Packed1024.halves_injective {x y : Packed1024} (e : x.halves = y.halves) : x = y := by
  rw [← Packed1024.ofHalves_lowHalf_highHalf x, ← Packed1024.ofHalves_lowHalf_highHalf y]
  exact congrArg (fun p => Packed1024.ofHalves p.1 p.2) e

@[simp] theorem Packed1024.ofHalves_zero : Packed1024.ofHalves 0 0 = 0 := PackedNat.join_zero_zero

@[simp] theorem Packed1024.lowHalf_zero : (0 : Packed1024).lowHalf = 0 :=
  PackedNat.low_zero 512 512

@[simp] theorem Packed1024.highHalf_zero : (0 : Packed1024).highHalf = 0 :=
  PackedNat.high_zero 512 512

theorem Packed1024.ofHalves_xor (a c b d : Packed512) :
    Packed1024.ofHalves a b ^^^ Packed1024.ofHalves c d =
      Packed1024.ofHalves (a ^^^ c) (b ^^^ d) :=
  PackedNat.join_xor a c b d

theorem Packed1024.lowHalf_xor (x y : Packed1024) :
    (x ^^^ y).lowHalf = x.lowHalf ^^^ y.lowHalf :=
  PackedNat.low_xor 512 512 x y

theorem Packed1024.highHalf_xor (x y : Packed1024) :
    (x ^^^ y).highHalf = x.highHalf ^^^ y.highHalf :=
  PackedNat.high_xor 512 512 x y

theorem Packed1024.getByte_ofHalves (lo hi : Packed512) (i : Nat) :
    (Packed1024.ofHalves lo hi).getByte i =
      if i < 64 then lo.getByte i else hi.getByte (i - 64) :=
  PackedNat.getByte_join lo hi (by decide) i

theorem Packed1024.getByte_lowHalf (x : Packed1024) {i : Nat} (hi : i < 64) :
    x.lowHalf.getByte i = x.getByte i :=
  PackedNat.getByte_low 512 512 x (by decide) hi

theorem Packed1024.getByte_highHalf (x : Packed1024) (i : Nat) :
    x.highHalf.getByte i = x.getByte (64 + i) :=
  PackedNat.getByte_high 512 512 x (by decide) i

theorem Packed1024.length_toListLE (x : Packed1024) : x.toListLE.length = 128 :=
  PackedNat.length_toListLE x

theorem Packed1024.toListLE_ofHalves (lo hi : Packed512) :
    (Packed1024.ofHalves lo hi).toListLE = lo.toListLE ++ hi.toListLE :=
  PackedNat.toListLE_join lo hi (by decide) (by decide)

theorem Packed1024.setByte_ofHalves_low (lo hi : Packed512) (i : Fin 128) (h : i.val < 64)
    (v : UInt8) :
    (Packed1024.ofHalves lo hi).setByte i v =
      Packed1024.ofHalves (lo.setByte ⟨i.val, h⟩ v) hi :=
  PackedNat.setByte_join_low lo hi (by decide) i h v

theorem Packed1024.setByte_ofHalves_high (lo hi : Packed512) (i : Fin 128) (h : 64 ≤ i.val)
    (v : UInt8) :
    (Packed1024.ofHalves lo hi).setByte i v =
      Packed1024.ofHalves lo (hi.setByte ⟨i.val - 64, by omega⟩ v) :=
  PackedNat.setByte_join_high lo hi (by decide) i h v

/-! ## `Packed2048` -/

theorem Packed2048.lowHalf_val_eq (x : Packed2048) :
    x.lowHalf.val = Nat.land x.val (PackedNat.mask 1024) := by
  show (PackedNat.low 1024 1024 x).val = _; rfl

theorem Packed2048.highHalf_val_eq (x : Packed2048) :
    x.highHalf.val = Nat.shiftRight x.val 1024 := by
  show (PackedNat.high 1024 1024 x).val = _; rfl

theorem Packed2048.val_lowHalf (x : Packed2048) : x.lowHalf.val = x.val % 2 ^ 1024 :=
  PackedNat.val_low 1024 1024 x

theorem Packed2048.val_highHalf (x : Packed2048) : x.highHalf.val = x.val / 2 ^ 1024 :=
  PackedNat.val_high 1024 1024 x

theorem Packed2048.val_ofHalves (lo hi : Packed1024) :
    (Packed2048.ofHalves lo hi).val = lo.val + 2 ^ 1024 * hi.val :=
  PackedNat.val_join lo hi

@[simp] theorem Packed2048.lowHalf_ofHalves (lo hi : Packed1024) :
    (Packed2048.ofHalves lo hi).lowHalf = lo :=
  PackedNat.low_join lo hi

@[simp] theorem Packed2048.highHalf_ofHalves (lo hi : Packed1024) :
    (Packed2048.ofHalves lo hi).highHalf = hi :=
  PackedNat.high_join lo hi

@[simp] theorem Packed2048.ofHalves_lowHalf_highHalf (x : Packed2048) :
    Packed2048.ofHalves x.lowHalf x.highHalf = x :=
  PackedNat.join_low_high 1024 1024 x

theorem Packed2048.halves_injective {x y : Packed2048} (e : x.halves = y.halves) : x = y := by
  rw [← Packed2048.ofHalves_lowHalf_highHalf x, ← Packed2048.ofHalves_lowHalf_highHalf y]
  exact congrArg (fun p => Packed2048.ofHalves p.1 p.2) e

@[simp] theorem Packed2048.ofHalves_zero : Packed2048.ofHalves 0 0 = 0 := PackedNat.join_zero_zero

@[simp] theorem Packed2048.lowHalf_zero : (0 : Packed2048).lowHalf = 0 :=
  PackedNat.low_zero 1024 1024

@[simp] theorem Packed2048.highHalf_zero : (0 : Packed2048).highHalf = 0 :=
  PackedNat.high_zero 1024 1024

theorem Packed2048.ofHalves_xor (a c b d : Packed1024) :
    Packed2048.ofHalves a b ^^^ Packed2048.ofHalves c d =
      Packed2048.ofHalves (a ^^^ c) (b ^^^ d) :=
  PackedNat.join_xor a c b d

theorem Packed2048.lowHalf_xor (x y : Packed2048) :
    (x ^^^ y).lowHalf = x.lowHalf ^^^ y.lowHalf :=
  PackedNat.low_xor 1024 1024 x y

theorem Packed2048.highHalf_xor (x y : Packed2048) :
    (x ^^^ y).highHalf = x.highHalf ^^^ y.highHalf :=
  PackedNat.high_xor 1024 1024 x y

theorem Packed2048.getByte_ofHalves (lo hi : Packed1024) (i : Nat) :
    (Packed2048.ofHalves lo hi).getByte i =
      if i < 128 then lo.getByte i else hi.getByte (i - 128) :=
  PackedNat.getByte_join lo hi (by decide) i

theorem Packed2048.getByte_lowHalf (x : Packed2048) {i : Nat} (hi : i < 128) :
    x.lowHalf.getByte i = x.getByte i :=
  PackedNat.getByte_low 1024 1024 x (by decide) hi

theorem Packed2048.getByte_highHalf (x : Packed2048) (i : Nat) :
    x.highHalf.getByte i = x.getByte (128 + i) :=
  PackedNat.getByte_high 1024 1024 x (by decide) i

theorem Packed2048.length_toListLE (x : Packed2048) : x.toListLE.length = 256 :=
  PackedNat.length_toListLE x

theorem Packed2048.toListLE_ofHalves (lo hi : Packed1024) :
    (Packed2048.ofHalves lo hi).toListLE = lo.toListLE ++ hi.toListLE :=
  PackedNat.toListLE_join lo hi (by decide) (by decide)

theorem Packed2048.setByte_ofHalves_low (lo hi : Packed1024) (i : Fin 256) (h : i.val < 128)
    (v : UInt8) :
    (Packed2048.ofHalves lo hi).setByte i v =
      Packed2048.ofHalves (lo.setByte ⟨i.val, h⟩ v) hi :=
  PackedNat.setByte_join_low lo hi (by decide) i h v

theorem Packed2048.setByte_ofHalves_high (lo hi : Packed1024) (i : Fin 256) (h : 128 ≤ i.val)
    (v : UInt8) :
    (Packed2048.ofHalves lo hi).setByte i v =
      Packed2048.ofHalves lo (hi.setByte ⟨i.val - 128, by omega⟩ v) :=
  PackedNat.setByte_join_high lo hi (by decide) i h v

/-! ## `Packed4096` -/

theorem Packed4096.lowHalf_val_eq (x : Packed4096) :
    x.lowHalf.val = Nat.land x.val (PackedNat.mask 2048) := by
  show (PackedNat.low 2048 2048 x).val = _; rfl

theorem Packed4096.highHalf_val_eq (x : Packed4096) :
    x.highHalf.val = Nat.shiftRight x.val 2048 := by
  show (PackedNat.high 2048 2048 x).val = _; rfl

theorem Packed4096.val_lowHalf (x : Packed4096) : x.lowHalf.val = x.val % 2 ^ 2048 :=
  PackedNat.val_low 2048 2048 x

theorem Packed4096.val_highHalf (x : Packed4096) : x.highHalf.val = x.val / 2 ^ 2048 :=
  PackedNat.val_high 2048 2048 x

theorem Packed4096.val_ofHalves (lo hi : Packed2048) :
    (Packed4096.ofHalves lo hi).val = lo.val + 2 ^ 2048 * hi.val :=
  PackedNat.val_join lo hi

@[simp] theorem Packed4096.lowHalf_ofHalves (lo hi : Packed2048) :
    (Packed4096.ofHalves lo hi).lowHalf = lo :=
  PackedNat.low_join lo hi

@[simp] theorem Packed4096.highHalf_ofHalves (lo hi : Packed2048) :
    (Packed4096.ofHalves lo hi).highHalf = hi :=
  PackedNat.high_join lo hi

@[simp] theorem Packed4096.ofHalves_lowHalf_highHalf (x : Packed4096) :
    Packed4096.ofHalves x.lowHalf x.highHalf = x :=
  PackedNat.join_low_high 2048 2048 x

theorem Packed4096.halves_injective {x y : Packed4096} (e : x.halves = y.halves) : x = y := by
  rw [← Packed4096.ofHalves_lowHalf_highHalf x, ← Packed4096.ofHalves_lowHalf_highHalf y]
  exact congrArg (fun p => Packed4096.ofHalves p.1 p.2) e

@[simp] theorem Packed4096.ofHalves_zero : Packed4096.ofHalves 0 0 = 0 := PackedNat.join_zero_zero

@[simp] theorem Packed4096.lowHalf_zero : (0 : Packed4096).lowHalf = 0 :=
  PackedNat.low_zero 2048 2048

@[simp] theorem Packed4096.highHalf_zero : (0 : Packed4096).highHalf = 0 :=
  PackedNat.high_zero 2048 2048

theorem Packed4096.ofHalves_xor (a c b d : Packed2048) :
    Packed4096.ofHalves a b ^^^ Packed4096.ofHalves c d =
      Packed4096.ofHalves (a ^^^ c) (b ^^^ d) :=
  PackedNat.join_xor a c b d

theorem Packed4096.lowHalf_xor (x y : Packed4096) :
    (x ^^^ y).lowHalf = x.lowHalf ^^^ y.lowHalf :=
  PackedNat.low_xor 2048 2048 x y

theorem Packed4096.highHalf_xor (x y : Packed4096) :
    (x ^^^ y).highHalf = x.highHalf ^^^ y.highHalf :=
  PackedNat.high_xor 2048 2048 x y

theorem Packed4096.getByte_ofHalves (lo hi : Packed2048) (i : Nat) :
    (Packed4096.ofHalves lo hi).getByte i =
      if i < 256 then lo.getByte i else hi.getByte (i - 256) :=
  PackedNat.getByte_join lo hi (by decide) i

theorem Packed4096.getByte_lowHalf (x : Packed4096) {i : Nat} (hi : i < 256) :
    x.lowHalf.getByte i = x.getByte i :=
  PackedNat.getByte_low 2048 2048 x (by decide) hi

theorem Packed4096.getByte_highHalf (x : Packed4096) (i : Nat) :
    x.highHalf.getByte i = x.getByte (256 + i) :=
  PackedNat.getByte_high 2048 2048 x (by decide) i

theorem Packed4096.length_toListLE (x : Packed4096) : x.toListLE.length = 512 :=
  PackedNat.length_toListLE x

theorem Packed4096.toListLE_ofHalves (lo hi : Packed2048) :
    (Packed4096.ofHalves lo hi).toListLE = lo.toListLE ++ hi.toListLE :=
  PackedNat.toListLE_join lo hi (by decide) (by decide)

theorem Packed4096.setByte_ofHalves_low (lo hi : Packed2048) (i : Fin 512) (h : i.val < 256)
    (v : UInt8) :
    (Packed4096.ofHalves lo hi).setByte i v =
      Packed4096.ofHalves (lo.setByte ⟨i.val, h⟩ v) hi :=
  PackedNat.setByte_join_low lo hi (by decide) i h v

theorem Packed4096.setByte_ofHalves_high (lo hi : Packed2048) (i : Fin 512) (h : 256 ≤ i.val)
    (v : UInt8) :
    (Packed4096.ofHalves lo hi).setByte i v =
      Packed4096.ofHalves lo (hi.setByte ⟨i.val - 256, by omega⟩ v) :=
  PackedNat.setByte_join_high lo hi (by decide) i h v

/-! ## `Packed8192` -/

theorem Packed8192.lowHalf_val_eq (x : Packed8192) :
    x.lowHalf.val = Nat.land x.val (PackedNat.mask 4096) := by
  show (PackedNat.low 4096 4096 x).val = _; rfl

theorem Packed8192.highHalf_val_eq (x : Packed8192) :
    x.highHalf.val = Nat.shiftRight x.val 4096 := by
  show (PackedNat.high 4096 4096 x).val = _; rfl

theorem Packed8192.val_lowHalf (x : Packed8192) : x.lowHalf.val = x.val % 2 ^ 4096 :=
  PackedNat.val_low 4096 4096 x

theorem Packed8192.val_highHalf (x : Packed8192) : x.highHalf.val = x.val / 2 ^ 4096 :=
  PackedNat.val_high 4096 4096 x

theorem Packed8192.val_ofHalves (lo hi : Packed4096) :
    (Packed8192.ofHalves lo hi).val = lo.val + 2 ^ 4096 * hi.val :=
  PackedNat.val_join lo hi

@[simp] theorem Packed8192.lowHalf_ofHalves (lo hi : Packed4096) :
    (Packed8192.ofHalves lo hi).lowHalf = lo :=
  PackedNat.low_join lo hi

@[simp] theorem Packed8192.highHalf_ofHalves (lo hi : Packed4096) :
    (Packed8192.ofHalves lo hi).highHalf = hi :=
  PackedNat.high_join lo hi

@[simp] theorem Packed8192.ofHalves_lowHalf_highHalf (x : Packed8192) :
    Packed8192.ofHalves x.lowHalf x.highHalf = x :=
  PackedNat.join_low_high 4096 4096 x

theorem Packed8192.halves_injective {x y : Packed8192} (e : x.halves = y.halves) : x = y := by
  rw [← Packed8192.ofHalves_lowHalf_highHalf x, ← Packed8192.ofHalves_lowHalf_highHalf y]
  exact congrArg (fun p => Packed8192.ofHalves p.1 p.2) e

@[simp] theorem Packed8192.ofHalves_zero : Packed8192.ofHalves 0 0 = 0 := PackedNat.join_zero_zero

@[simp] theorem Packed8192.lowHalf_zero : (0 : Packed8192).lowHalf = 0 :=
  PackedNat.low_zero 4096 4096

@[simp] theorem Packed8192.highHalf_zero : (0 : Packed8192).highHalf = 0 :=
  PackedNat.high_zero 4096 4096

theorem Packed8192.ofHalves_xor (a c b d : Packed4096) :
    Packed8192.ofHalves a b ^^^ Packed8192.ofHalves c d =
      Packed8192.ofHalves (a ^^^ c) (b ^^^ d) :=
  PackedNat.join_xor a c b d

theorem Packed8192.lowHalf_xor (x y : Packed8192) :
    (x ^^^ y).lowHalf = x.lowHalf ^^^ y.lowHalf :=
  PackedNat.low_xor 4096 4096 x y

theorem Packed8192.highHalf_xor (x y : Packed8192) :
    (x ^^^ y).highHalf = x.highHalf ^^^ y.highHalf :=
  PackedNat.high_xor 4096 4096 x y

theorem Packed8192.getByte_ofHalves (lo hi : Packed4096) (i : Nat) :
    (Packed8192.ofHalves lo hi).getByte i =
      if i < 512 then lo.getByte i else hi.getByte (i - 512) :=
  PackedNat.getByte_join lo hi (by decide) i

theorem Packed8192.getByte_lowHalf (x : Packed8192) {i : Nat} (hi : i < 512) :
    x.lowHalf.getByte i = x.getByte i :=
  PackedNat.getByte_low 4096 4096 x (by decide) hi

theorem Packed8192.getByte_highHalf (x : Packed8192) (i : Nat) :
    x.highHalf.getByte i = x.getByte (512 + i) :=
  PackedNat.getByte_high 4096 4096 x (by decide) i

theorem Packed8192.length_toListLE (x : Packed8192) : x.toListLE.length = 1024 :=
  PackedNat.length_toListLE x

theorem Packed8192.toListLE_ofHalves (lo hi : Packed4096) :
    (Packed8192.ofHalves lo hi).toListLE = lo.toListLE ++ hi.toListLE :=
  PackedNat.toListLE_join lo hi (by decide) (by decide)

theorem Packed8192.setByte_ofHalves_low (lo hi : Packed4096) (i : Fin 1024) (h : i.val < 512)
    (v : UInt8) :
    (Packed8192.ofHalves lo hi).setByte i v =
      Packed8192.ofHalves (lo.setByte ⟨i.val, h⟩ v) hi :=
  PackedNat.setByte_join_low lo hi (by decide) i h v

theorem Packed8192.setByte_ofHalves_high (lo hi : Packed4096) (i : Fin 1024) (h : 512 ≤ i.val)
    (v : UInt8) :
    (Packed8192.ofHalves lo hi).setByte i v =
      Packed8192.ofHalves lo (hi.setByte ⟨i.val - 512, by omega⟩ v) :=
  PackedNat.setByte_join_high lo hi (by decide) i h v

/-! ## `Packed16384` -/

theorem Packed16384.lowHalf_val_eq (x : Packed16384) :
    x.lowHalf.val = Nat.land x.val (PackedNat.mask 8192) := by
  show (PackedNat.low 8192 8192 x).val = _; rfl

theorem Packed16384.highHalf_val_eq (x : Packed16384) :
    x.highHalf.val = Nat.shiftRight x.val 8192 := by
  show (PackedNat.high 8192 8192 x).val = _; rfl

theorem Packed16384.val_lowHalf (x : Packed16384) : x.lowHalf.val = x.val % 2 ^ 8192 :=
  PackedNat.val_low 8192 8192 x

theorem Packed16384.val_highHalf (x : Packed16384) : x.highHalf.val = x.val / 2 ^ 8192 :=
  PackedNat.val_high 8192 8192 x

theorem Packed16384.val_ofHalves (lo hi : Packed8192) :
    (Packed16384.ofHalves lo hi).val = lo.val + 2 ^ 8192 * hi.val :=
  PackedNat.val_join lo hi

@[simp] theorem Packed16384.lowHalf_ofHalves (lo hi : Packed8192) :
    (Packed16384.ofHalves lo hi).lowHalf = lo :=
  PackedNat.low_join lo hi

@[simp] theorem Packed16384.highHalf_ofHalves (lo hi : Packed8192) :
    (Packed16384.ofHalves lo hi).highHalf = hi :=
  PackedNat.high_join lo hi

@[simp] theorem Packed16384.ofHalves_lowHalf_highHalf (x : Packed16384) :
    Packed16384.ofHalves x.lowHalf x.highHalf = x :=
  PackedNat.join_low_high 8192 8192 x

theorem Packed16384.halves_injective {x y : Packed16384} (e : x.halves = y.halves) : x = y := by
  rw [← Packed16384.ofHalves_lowHalf_highHalf x, ← Packed16384.ofHalves_lowHalf_highHalf y]
  exact congrArg (fun p => Packed16384.ofHalves p.1 p.2) e

@[simp] theorem Packed16384.ofHalves_zero : Packed16384.ofHalves 0 0 = 0 := PackedNat.join_zero_zero

@[simp] theorem Packed16384.lowHalf_zero : (0 : Packed16384).lowHalf = 0 :=
  PackedNat.low_zero 8192 8192

@[simp] theorem Packed16384.highHalf_zero : (0 : Packed16384).highHalf = 0 :=
  PackedNat.high_zero 8192 8192

theorem Packed16384.ofHalves_xor (a c b d : Packed8192) :
    Packed16384.ofHalves a b ^^^ Packed16384.ofHalves c d =
      Packed16384.ofHalves (a ^^^ c) (b ^^^ d) :=
  PackedNat.join_xor a c b d

theorem Packed16384.lowHalf_xor (x y : Packed16384) :
    (x ^^^ y).lowHalf = x.lowHalf ^^^ y.lowHalf :=
  PackedNat.low_xor 8192 8192 x y

theorem Packed16384.highHalf_xor (x y : Packed16384) :
    (x ^^^ y).highHalf = x.highHalf ^^^ y.highHalf :=
  PackedNat.high_xor 8192 8192 x y

theorem Packed16384.getByte_ofHalves (lo hi : Packed8192) (i : Nat) :
    (Packed16384.ofHalves lo hi).getByte i =
      if i < 1024 then lo.getByte i else hi.getByte (i - 1024) :=
  PackedNat.getByte_join lo hi (by decide) i

theorem Packed16384.getByte_lowHalf (x : Packed16384) {i : Nat} (hi : i < 1024) :
    x.lowHalf.getByte i = x.getByte i :=
  PackedNat.getByte_low 8192 8192 x (by decide) hi

theorem Packed16384.getByte_highHalf (x : Packed16384) (i : Nat) :
    x.highHalf.getByte i = x.getByte (1024 + i) :=
  PackedNat.getByte_high 8192 8192 x (by decide) i

theorem Packed16384.length_toListLE (x : Packed16384) : x.toListLE.length = 2048 :=
  PackedNat.length_toListLE x

theorem Packed16384.toListLE_ofHalves (lo hi : Packed8192) :
    (Packed16384.ofHalves lo hi).toListLE = lo.toListLE ++ hi.toListLE :=
  PackedNat.toListLE_join lo hi (by decide) (by decide)

theorem Packed16384.setByte_ofHalves_low (lo hi : Packed8192) (i : Fin 2048) (h : i.val < 1024)
    (v : UInt8) :
    (Packed16384.ofHalves lo hi).setByte i v =
      Packed16384.ofHalves (lo.setByte ⟨i.val, h⟩ v) hi :=
  PackedNat.setByte_join_low lo hi (by decide) i h v

theorem Packed16384.setByte_ofHalves_high (lo hi : Packed8192) (i : Fin 2048) (h : 1024 ≤ i.val)
    (v : UInt8) :
    (Packed16384.ofHalves lo hi).setByte i v =
      Packed16384.ofHalves lo (hi.setByte ⟨i.val - 1024, by omega⟩ v) :=
  PackedNat.setByte_join_high lo hi (by decide) i h v

/-! ## `Packed32768` -/

theorem Packed32768.lowHalf_val_eq (x : Packed32768) :
    x.lowHalf.val = Nat.land x.val (PackedNat.mask 16384) := by
  show (PackedNat.low 16384 16384 x).val = _; rfl

theorem Packed32768.highHalf_val_eq (x : Packed32768) :
    x.highHalf.val = Nat.shiftRight x.val 16384 := by
  show (PackedNat.high 16384 16384 x).val = _; rfl

theorem Packed32768.val_lowHalf (x : Packed32768) : x.lowHalf.val = x.val % 2 ^ 16384 :=
  PackedNat.val_low 16384 16384 x

theorem Packed32768.val_highHalf (x : Packed32768) : x.highHalf.val = x.val / 2 ^ 16384 :=
  PackedNat.val_high 16384 16384 x

theorem Packed32768.val_ofHalves (lo hi : Packed16384) :
    (Packed32768.ofHalves lo hi).val = lo.val + 2 ^ 16384 * hi.val :=
  PackedNat.val_join lo hi

@[simp] theorem Packed32768.lowHalf_ofHalves (lo hi : Packed16384) :
    (Packed32768.ofHalves lo hi).lowHalf = lo :=
  PackedNat.low_join lo hi

@[simp] theorem Packed32768.highHalf_ofHalves (lo hi : Packed16384) :
    (Packed32768.ofHalves lo hi).highHalf = hi :=
  PackedNat.high_join lo hi

@[simp] theorem Packed32768.ofHalves_lowHalf_highHalf (x : Packed32768) :
    Packed32768.ofHalves x.lowHalf x.highHalf = x :=
  PackedNat.join_low_high 16384 16384 x

theorem Packed32768.halves_injective {x y : Packed32768} (e : x.halves = y.halves) : x = y := by
  rw [← Packed32768.ofHalves_lowHalf_highHalf x, ← Packed32768.ofHalves_lowHalf_highHalf y]
  exact congrArg (fun p => Packed32768.ofHalves p.1 p.2) e

@[simp] theorem Packed32768.ofHalves_zero : Packed32768.ofHalves 0 0 = 0 := PackedNat.join_zero_zero

@[simp] theorem Packed32768.lowHalf_zero : (0 : Packed32768).lowHalf = 0 :=
  PackedNat.low_zero 16384 16384

@[simp] theorem Packed32768.highHalf_zero : (0 : Packed32768).highHalf = 0 :=
  PackedNat.high_zero 16384 16384

theorem Packed32768.ofHalves_xor (a c b d : Packed16384) :
    Packed32768.ofHalves a b ^^^ Packed32768.ofHalves c d =
      Packed32768.ofHalves (a ^^^ c) (b ^^^ d) :=
  PackedNat.join_xor a c b d

theorem Packed32768.lowHalf_xor (x y : Packed32768) :
    (x ^^^ y).lowHalf = x.lowHalf ^^^ y.lowHalf :=
  PackedNat.low_xor 16384 16384 x y

theorem Packed32768.highHalf_xor (x y : Packed32768) :
    (x ^^^ y).highHalf = x.highHalf ^^^ y.highHalf :=
  PackedNat.high_xor 16384 16384 x y

theorem Packed32768.getByte_ofHalves (lo hi : Packed16384) (i : Nat) :
    (Packed32768.ofHalves lo hi).getByte i =
      if i < 2048 then lo.getByte i else hi.getByte (i - 2048) :=
  PackedNat.getByte_join lo hi (by decide) i

theorem Packed32768.getByte_lowHalf (x : Packed32768) {i : Nat} (hi : i < 2048) :
    x.lowHalf.getByte i = x.getByte i :=
  PackedNat.getByte_low 16384 16384 x (by decide) hi

theorem Packed32768.getByte_highHalf (x : Packed32768) (i : Nat) :
    x.highHalf.getByte i = x.getByte (2048 + i) :=
  PackedNat.getByte_high 16384 16384 x (by decide) i

theorem Packed32768.length_toListLE (x : Packed32768) : x.toListLE.length = 4096 :=
  PackedNat.length_toListLE x

theorem Packed32768.toListLE_ofHalves (lo hi : Packed16384) :
    (Packed32768.ofHalves lo hi).toListLE = lo.toListLE ++ hi.toListLE :=
  PackedNat.toListLE_join lo hi (by decide) (by decide)

theorem Packed32768.setByte_ofHalves_low (lo hi : Packed16384) (i : Fin 4096) (h : i.val < 2048)
    (v : UInt8) :
    (Packed32768.ofHalves lo hi).setByte i v =
      Packed32768.ofHalves (lo.setByte ⟨i.val, h⟩ v) hi :=
  PackedNat.setByte_join_low lo hi (by decide) i h v

theorem Packed32768.setByte_ofHalves_high (lo hi : Packed16384) (i : Fin 4096) (h : 2048 ≤ i.val)
    (v : UInt8) :
    (Packed32768.ofHalves lo hi).setByte i v =
      Packed32768.ofHalves lo (hi.setByte ⟨i.val - 2048, by omega⟩ v) :=
  PackedNat.setByte_join_high lo hi (by decide) i h v

end Silmaril
