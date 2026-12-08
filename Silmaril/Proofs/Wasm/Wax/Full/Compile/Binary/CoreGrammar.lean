module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.CoreGrammar.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Encodes.Thms
public import Silmaril.Wasm.Binaryen.Exe.EncodeBaseSound
import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Proofs: the writer's bytes for fragment instructions are in the Core grammar

Structural recursion on the nested instruction lists. Each case builds the writer's `Emits` and
the Core grammar derivation together. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Binary.CoreGrammar
open Silmaril.Wasm.Wax.Full.Binary.Decode (Emits)
open Silmaril.Wasm.Wax.Full.Binary (uleb)

theorem frag_list_append : ∀ (l₁ l₂ : List BInstr),
    Frag.list (l₁ ++ l₂) = (Frag.list l₁ && Frag.list l₂)
  | [], _ => by simp [Frag.list]
  | i :: is, l₂ => by simp [Frag.list, frag_list_append is l₂, Bool.and_assoc]

theorem emits_bytes (l : List UInt8) : Emits (Binary.bytes l) l := fun _ => rfl

theorem emits_byte (n : Nat) : Emits (Binary.byte n) [n.toUInt8] := fun _ => rfl

theorem emits_bind {e₁ e₂ : Binary.Enc Unit} {b₁ b₂ : List UInt8} (h₁ : Emits e₁ b₁)
    (h₂ : Emits e₂ b₂) : Emits (do e₁; e₂) (b₁ ++ b₂) := by
  intro s
  rw [StateT.run_bind, h₁ s]
  simp only [bind, Except.bind]
  rw [h₂]
  simp

theorem emits_pure : Emits (pure () : Binary.Enc Unit) [] := fun s => by simp; rfl

theorem emits_u32 {n : Nat} (w : String) (h : n < 2 ^ 32) : Emits (Binary.u32 n w) (uleb n) := by
  intro s
  have h' : n < 4294967296 := h
  simp only [Binary.u32, Binary.u32?, h', ↓reduceIte]
  rfl

/-- What an instruction emits from any state is what `instrBytes` returns. -/
theorem instrBytes_of_emits {i : BInstr} {b : List UInt8} (h : Emits (Binary.instr i) b) :
    Binary.instrBytes i = .ok b := by
  unfold Binary.instrBytes Binary.run
  rw [h {}]
  simp [Except.map]

/-- A successful index projection: the writer's `u32` and the Core index production. -/
theorem idx_case {k : Silmaril.Wasm.IndexKind} {w w' : String} {x : Nat}
    {y : Silmaril.Wasm.Idx k} (h : Bridge.toCoreIdx w x = .ok y) :
    Emits (Binary.u32 x w') (uleb x) ∧ Silmaril.Wasm.Binary.Index (uleb x) y := by
  unfold Bridge.toCoreIdx at h
  split at h
  · rename_i hx
    cases h
    exact ⟨emits_u32 w' hx, Bridge.uleb_U32 hx⟩
  · cases h

theorem bind_ok1 {ε α β : Type} {r : Except ε α} {f : α → β} {c : β}
    (h : (r >>= fun y => Except.ok (f y)) = .ok c) : ∃ y, r = .ok y ∧ f y = c := by
  cases r with
  | error e => cases h
  | ok y => exact ⟨y, rfl, Except.ok.inj h⟩

theorem bind_ok2 {ε α β γ : Type} {r : Except ε α} {s : Except ε β} {f : α → β → γ} {c : γ}
    (h : (r >>= fun y => s >>= fun z => Except.ok (f y z)) = .ok c) :
    ∃ y z, r = .ok y ∧ s = .ok z ∧ f y z = c := by
  cases r with
  | error e => cases h
  | ok y =>
    cases s with
    | error e => cases h
    | ok z => exact ⟨y, z, rfl, rfl, Except.ok.inj h⟩

theorem bind_ok3 {ε α β γ δ : Type} {r : Except ε α} {s : Except ε β} {u : Except ε γ}
    {f : α → β → γ → δ} {c : δ}
    (h : (r >>= fun y => s >>= fun z => u >>= fun w => Except.ok (f y z w)) = .ok c) :
    ∃ y z w, r = .ok y ∧ s = .ok z ∧ u = .ok w ∧ f y z w = c := by
  cases r with
  | error e => cases h
  | ok y =>
    cases s with
    | error e => cases h
    | ok z =>
      cases u with
      | error e => cases h
      | ok w => exact ⟨y, z, w, rfl, rfl, rfl, Except.ok.inj h⟩

open Silmaril.Wasm.Binary.Core in
theorem bt_case {F : Forms} {bt : Option (BlockType Spelling.binary)} {t : Silmaril.Wasm.BlockType}
    (hf : Frag.blockType bt = true) (h : Bridge.toCoreBlockType bt = .ok t) :
    ∃ b, Emits (Binary.blockType bt) b ∧ Silmaril.Wasm.Binary.Core.BlockType F b t := by
  match bt, hf with
  | none, _ =>
    cases h
    exact ⟨[0x40], emits_byte 0x40, .empty⟩
  | some (.valType v), hf =>
    simp only [Frag.blockType] at hf
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    cases v <;> simp [Frag.valType] at hf <;> cases hy
    · exact ⟨[0x7F], emits_byte 0x7F, .value (.num .i32)⟩
    · exact ⟨[0x7E], emits_byte 0x7E, .value (.num .i64)⟩
    · exact ⟨[0x7D], emits_byte 0x7D, .value (.num .f32)⟩
    · exact ⟨[0x7C], emits_byte 0x7C, .value (.num .f64)⟩

theorem sleb_eq_encS (i : Int) : Binary.sleb i = Silmaril.Wasm.Binaryen.Exe.encS i := by
  induction h : i.natAbs using Nat.strongRecOn generalizing i with
  | _ n ih =>
    rw [Binary.sleb, Silmaril.Wasm.Binaryen.Exe.encS]
    split <;> rename_i hs
    · simp
    · rw [ih (i / 128).natAbs (by omega) (i / 128) rfl]
      congr 1
      have : 0 ≤ i % 128 := Int.emod_nonneg _ (by decide)
      show (128 + (i % 128).toNat).toUInt8 = UInt8.ofNat (i % 128 + 128).toNat
      have e : (i % 128 + 128).toNat = 128 + (i % 128).toNat := by omega
      rw [e]

theorem signedOf_range {N b : Nat} (hN : 0 < N) (hb : b < 2 ^ N) :
    -(2 ^ (N - 1) : Int) ≤ Binary.signedOf N b ∧ Binary.signedOf N b < 2 ^ (N - 1) := by
  obtain ⟨P, hP⟩ : ∃ P, 2 ^ (N - 1) = P := ⟨_, rfl⟩
  have h2 : (2 : Nat) ^ N = 2 * P := by
    rw [← hP, ← Nat.pow_succ']; congr 1; omega
  have hc : ((2 : Int) ^ (N - 1)) = (P : Int) := by rw [← hP]; push_cast; rfl
  have hc2 : ((2 : Int) ^ N) = 2 * (P : Int) := by exact_mod_cast h2
  unfold Binary.signedOf
  rw [hP] at *
  split <;> rename_i h <;> simp only [hc, hc2] <;> constructor <;> omega

theorem ofInt_signedOf {N b : Nat} (hb : b < 2 ^ N) :
    BitVec.ofInt N (Binary.signedOf N b) = BitVec.ofNat N b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ N = M := ⟨_, rfl⟩
  have hMi : ((2 : Int) ^ N) = (M : Int) := by rw [← hM]; push_cast; rfl
  rw [hM] at hb ⊢
  have hlt : (b : Int) < M := by exact_mod_cast hb
  unfold Binary.signedOf
  split
  · rw [Int.emod_eq_of_lt (by omega) hlt]; simp
  · rw [hMi, show ((b : Int) - M) = b + (M : Int) * (-1) by omega, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) hlt]
    simp

theorem toBitVec_ofNat32 (b : UInt32) : BitVec.ofNat 32 b.toNat = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp

theorem toBitVec_ofNat64 (b : UInt64) : BitVec.ofNat 64 b.toNat = b.toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp

theorem le_succ (n v : Nat) : Binary.le (n + 1) v = (v % 256).toUInt8 :: Binary.le n (v / 256) := by
  unfold Binary.le
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]

theorem littleEndian_le : ∀ (n v : Nat), Silmaril.Wasm.Binary.littleEndian (Binary.le n v) = v % 256 ^ n
  | 0, v => by simp [Binary.le, Silmaril.Wasm.Binary.littleEndian, Nat.mod_one]
  | n + 1, v => by
    rw [le_succ, Silmaril.Wasm.Binary.littleEndian, littleEndian_le n (v / 256)]
    have h : (v % 256).toUInt8.toNat = v % 256 := by
      simp [Nat.toUInt8]
    rw [h, show (256:Nat) ^ (n + 1) = 256 * 256 ^ n by rw [pow_succ'], Nat.mod_mul]
    
theorem le_length (n v : Nat) : (Binary.le n v).length = n := by simp [Binary.le]

/-- A float constant: the writer's little-endian bytes and the Core `fN` production. -/
theorem float_case {N n b : Nat} (hn : N / 8 = n) (hb : b < 2 ^ N) (h8 : 2 ^ N = 256 ^ n) :
    Silmaril.Wasm.Binary.FN N (Binary.le n b) (BitVec.ofNat N b) := by
  have := Silmaril.Wasm.Binary.FN.mk (N := N) (Binary.le n b) (by rw [le_length, hn])
  rwa [littleEndian_le, Nat.mod_eq_of_lt (h8 ▸ hb)] at this

/-- A signed constant: the writer's `sN` and the Core `iN` production at its bit pattern. -/
theorem const_case {N b : Nat} {w : String} (hN : 0 < N) (hb : b < 2 ^ N) :
    Emits (Binary.sN N (Binary.signedOf N b) w) (Silmaril.Wasm.Binaryen.Exe.encS (Binary.signedOf N b)) ∧
      Silmaril.Wasm.Binary.IN N (Silmaril.Wasm.Binaryen.Exe.encS (Binary.signedOf N b)) (BitVec.ofNat N b) := by
  obtain ⟨h1, h2⟩ := signedOf_range hN hb
  refine ⟨?_, ?_⟩
  · intro s
    simp only [Binary.sN, Binary.sN?, h1, h2, and_self, ↓reduceIte, sleb_eq_encS]
    rfl
  · have := Silmaril.Wasm.Binary.IN.mk (Silmaril.Wasm.Binaryen.Exe.encS_sound h1 h2 hN)
    rwa [ofInt_signedOf hb] at this

open Silmaril.Wasm.Binary.Core in
/-- An index instruction: an opcode byte and a `u32`. -/
theorem idx_instr {F : Forms} {k : Silmaril.Wasm.IndexKind} {op : Nat} {w w' : String} {x : Nat}
    {y : Silmaril.Wasm.Idx k} {ci : Silmaril.Wasm.Instr} (h : Bridge.toCoreIdx w x = .ok y)
    (hg : ∀ {b}, Silmaril.Wasm.Binary.Index b y → Silmaril.Wasm.Binary.Core.Instr F ([op.toUInt8] ++ b) ci) :
    ∃ b, Emits (do Binary.byte op; Binary.u32 x w') b ∧ Silmaril.Wasm.Binary.Core.Instr F b ci := by
  obtain ⟨he, hi⟩ := idx_case (w' := w') h
  exact ⟨_, emits_bind (emits_byte op) he, hg hi⟩

/-- A successfully projected label vector: the writer's `u32`s and the Core `Index` sequence. -/
theorem labels_case : ∀ {ls : List Nat} {ys : List Silmaril.Wasm.LabelIdx},
    Bridge.mapRes (Bridge.toCoreIdx "label") ls = .ok ys →
      ∃ b, Emits (ls.forM fun x => Binary.u32 x "label") b ∧
        Silmaril.Wasm.Binary.Seq Silmaril.Wasm.Binary.Index b ys ∧ ys.length = ls.length
  | [], ys, h => by
    cases h
    exact ⟨[], by simp only [List.forM]; exact emits_pure, .nil, rfl⟩
  | x :: xs, ys, h => by
    simp only [Bridge.mapRes] at h
    obtain ⟨y, ys', hy, hys, rfl⟩ := bind_ok2 h
    obtain ⟨he, hi⟩ := idx_case (w' := "label") hy
    obtain ⟨b, hb, hs, hl⟩ := labels_case hys
    exact ⟨uleb x ++ b, by simp only [List.forM]; exact emits_bind he hb, .cons hi hs,
      by simp [hl]⟩

theorem emits_u64 {n : Nat} (w : String) (h : n < 2 ^ 64) : Emits (Binary.u64 n w) (uleb n) := by
  intro s
  have h' : n < 18446744073709551616 := h
  simp only [Binary.u64, Binary.u64?, h', ↓reduceIte]
  rfl

theorem memarg_case {F : Silmaril.Wasm.Binary.Core.Forms} {m : MemArg} {ao : Silmaril.Wasm.MemArg}
    (hoff : m.offset < 2 ^ 32) (h : Bridge.toCoreMemArg m = .ok ao) :
    ∃ b, Emits (Binary.memArg m 0) b ∧ Silmaril.Wasm.Binary.Core.Memarg F b (⟨0⟩, ao) := by
  unfold Bridge.toCoreMemArg at h
  simp only at h
  split at h
  · rename_i hc
    obtain ⟨off, hoffr, rfl⟩ := bind_ok1 h
    unfold Bridge.toCoreFin at hoffr
    split at hoffr
    · cases hoffr
      have he : Nat.log2 m.align < 64 := hc.2.2
      have hcond : (m.align ≠ 0 && 2 ^ Nat.log2 m.align == m.align) = true := by
        simp [hc.1, hc.2.1]
      refine ⟨uleb (Nat.log2 m.align) ++ uleb m.offset, ?_, ?_⟩
      · simp only [Binary.memArg, hcond, ↓reduceIte]
        rw [ite_eq_left_of_eq_true _ _ (by decide)]
        exact emits_bind (emits_u32 _ (by omega)) (emits_u64 _ (by omega))
      · exact .mem0 (Bridge.uleb_U32 (by omega)) (by simpa using he)
          (.u32 (Bridge.uleb_U32 hoff))
    · cases hoffr
  · cases h

theorem idx0 {k : Silmaril.Wasm.IndexKind} {w : String} {y : Silmaril.Wasm.Idx k}
    (h : Bridge.toCoreIdx w 0 = .ok y) : y = ⟨0⟩ := by
  unfold Bridge.toCoreIdx at h
  simp at h
  cases h; rfl

/-- A memory instruction at memory 0: its opcode byte and its `memarg`. -/
theorem mem_instr {F : Silmaril.Wasm.Binary.Core.Forms} {op : UInt8}
    {mk : Silmaril.Wasm.MemIdx → Silmaril.Wasm.MemArg → Silmaril.Wasm.Instr} {m : MemArg}
    {ao : Silmaril.Wasm.MemArg} (hop : Silmaril.Wasm.Binary.Core.MemOp op mk)
    (hoff : m.offset < 2 ^ 32) (h : Bridge.toCoreMemArg m = .ok ao) :
    ∃ b, Emits (do Binary.byte op.toNat; Binary.memArg m 0) b ∧
      Silmaril.Wasm.Binary.Core.Instr F b (mk ⟨0⟩ ao) := by
  obtain ⟨b, he, hm⟩ := memarg_case (F := F) hoff h
  refine ⟨[op] ++ b, ?_, .mem hop hm⟩
  have := emits_bind (emits_byte op.toNat) he
  simpa using this

open Silmaril.Wasm.Binary.Core in
mutual

theorem instr_core {F : Forms} : ∀ (i : BInstr), Frag.instr i = true →
    ∀ {ci : Silmaril.Wasm.Instr}, Bridge.toCoreInstr i = .ok ci →
      ∃ b, Emits (Binary.instr i) b ∧ Silmaril.Wasm.Binary.Core.Instr F b ci
  | .block () bt body, hf, ci, h => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstr] at h
    obtain ⟨t, is, ht, hb, rfl⟩ := bind_ok2 h
    obtain ⟨bt', het, hgt⟩ := bt_case (F := F) hf.1 ht
    obtain ⟨bb, heb, hgb⟩ := list_core body hf.2 hb
    refine ⟨[0x02] ++ bt' ++ bb ++ [0x0B], ?_, .block hgt hgb⟩
    simp only [Binary.instr]
    simpa [List.append_assoc] using
      emits_bind (emits_byte 0x02) (emits_bind het (emits_bind heb (emits_byte 0x0B)))
  | .loop () bt body, hf, ci, h => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstr] at h
    obtain ⟨t, is, ht, hb, rfl⟩ := bind_ok2 h
    obtain ⟨bt', het, hgt⟩ := bt_case (F := F) hf.1 ht
    obtain ⟨bb, heb, hgb⟩ := list_core body hf.2 hb
    refine ⟨[0x03] ++ bt' ++ bb ++ [0x0B], ?_, .loop hgt hgb⟩
    simp only [Binary.instr]
    simpa [List.append_assoc] using
      emits_bind (emits_byte 0x03) (emits_bind het (emits_bind heb (emits_byte 0x0B)))
  | .if () bt th el, hf, ci, h => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstr] at h
    obtain ⟨t, is₁, is₂, ht, h1, h2, rfl⟩ := bind_ok3 h
    obtain ⟨bt', het, hgt⟩ := bt_case (F := F) hf.1.1 ht
    obtain ⟨b₁, he₁, hg₁⟩ := list_core th hf.1.2 h1
    obtain ⟨b₂, he₂, hg₂⟩ := list_core el hf.2 h2
    cases el with
    | nil =>
      simp only [Bridge.toCoreInstrs] at h2
      cases h2
      have hb₂ : b₂ = [] := by
        have := he₂ {}
        simp only [Binary.instrs] at this
        have h0 := emits_pure {}
        rw [this] at h0
        simpa using (Except.ok.inj h0)
      refine ⟨[0x04] ++ bt' ++ b₁ ++ [0x0B], ?_, .if_ hgt hg₁⟩
      simp only [Binary.instr, List.isEmpty_nil, ↓reduceIte]
      simpa [List.append_assoc] using
        emits_bind (emits_byte 0x04) (emits_bind het (emits_bind he₁
          (emits_bind emits_pure (emits_byte 0x0B))))
    | cons j js =>
      refine ⟨[0x04] ++ bt' ++ b₁ ++ [0x05] ++ b₂ ++ [0x0B], ?_, .ifElse hgt hg₁ hg₂⟩
      simp only [Binary.instr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      simpa [List.append_assoc] using
        emits_bind (emits_byte 0x04) (emits_bind het (emits_bind he₁
          (emits_bind (emits_bind (emits_byte 0x05) he₂) (emits_byte 0x0B))))
  | .localGet x, _, ci, h => by
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    simp only [Binary.instr]; exact idx_instr hy .localGet
  | .localSet x, _, ci, h => by
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    simp only [Binary.instr]; exact idx_instr hy .localSet
  | .localTee x, _, ci, h => by
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    simp only [Binary.instr]; exact idx_instr hy .localTee
  | .globalGet x, _, ci, h => by
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    simp only [Binary.instr]; exact idx_instr hy .globalGet
  | .globalSet x, _, ci, h => by
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    simp only [Binary.instr]; exact idx_instr hy .globalSet
  | .br x, _, ci, h => by
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    simp only [Binary.instr]; exact idx_instr hy .br
  | .brIf x, _, ci, h => by
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    simp only [Binary.instr]; exact idx_instr hy .brIf
  | .call x, _, ci, h => by
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    simp only [Binary.instr]; exact idx_instr hy .call
  | .returnCall x, _, ci, h => by
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    simp only [Binary.instr]; exact idx_instr hy .returnCall
  | .brTable ls d, hf, ci, h => by
    simp only [Frag.instr, decide_eq_true_eq] at hf
    obtain ⟨ys, y, hys, hy, rfl⟩ := bind_ok2 h
    obtain ⟨b, hb, hs, hl⟩ := labels_case hys
    obtain ⟨he, hi⟩ := idx_case (w' := "label") hy
    refine ⟨[0x0E] ++ (uleb ls.length ++ b) ++ uleb d, ?_,
      .brTable (.mk (by rw [hl]; exact Bridge.uleb_U32 hf) hs) hi⟩
    simp only [Binary.instr, Binary.vec]
    simpa [List.append_assoc] using
      emits_bind (emits_byte 0x0E) (emits_bind (emits_bind (emits_u32 _ hf) hb) he)
  | .load mem m t, hf, ci, h => by
    simp only [Frag.instr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    obtain ⟨rfl, hoff⟩ := hf
    obtain ⟨y, a, hy, ha, rfl⟩ := bind_ok2 h
    obtain rfl := idx0 hy
    simp only [Binary.instr]
    cases t
    · exact mem_instr (op := 0x28) .rx28 hoff ha
    · exact mem_instr (op := 0x29) .rx29 hoff ha
    · exact mem_instr (op := 0x2A) .rx2A hoff ha
    · exact mem_instr (op := 0x2B) .rx2B hoff ha
  | .store mem m t, hf, ci, h => by
    simp only [Frag.instr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    obtain ⟨rfl, hoff⟩ := hf
    obtain ⟨y, a, hy, ha, rfl⟩ := bind_ok2 h
    obtain rfl := idx0 hy
    simp only [Binary.instr]
    cases t
    · exact mem_instr (op := 0x36) .rx36 hoff ha
    · exact mem_instr (op := 0x37) .rx37 hoff ha
    · exact mem_instr (op := 0x38) .rx38 hoff ha
    · exact mem_instr (op := 0x39) .rx39 hoff ha
  | .loadS mem m t w sg, hf, ci, h => by
    simp only [Frag.instr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    obtain ⟨rfl, hoff⟩ := hf
    obtain ⟨y, a, p, hy, ha, hp, rfl⟩ := bind_ok3 h
    obtain rfl := idx0 hy
    simp only [Binary.instr]
    cases t <;> cases w <;> cases sg <;> simp only [Bridge.toCoreNarrow] at hp <;> cases hp <;>
      simp only [Binary.loadSCode, Binary.opt, pure_bind, Bridge.toCoreIntKind, Bridge.toCoreSign]
    · exact mem_instr (op := 0x2C) .rx2C hoff ha
    · exact mem_instr (op := 0x2D) .rx2D hoff ha
    · exact mem_instr (op := 0x2E) .rx2E hoff ha
    · exact mem_instr (op := 0x2F) .rx2F hoff ha
    · exact mem_instr (op := 0x30) .rx30 hoff ha
    · exact mem_instr (op := 0x31) .rx31 hoff ha
    · exact mem_instr (op := 0x32) .rx32 hoff ha
    · exact mem_instr (op := 0x33) .rx33 hoff ha
    · exact mem_instr (op := 0x34) .rx34 hoff ha
    · exact mem_instr (op := 0x35) .rx35 hoff ha
  | .storeS mem m t w, hf, ci, h => by
    simp only [Frag.instr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
    obtain ⟨rfl, hoff⟩ := hf
    obtain ⟨y, a, p, hy, ha, hp, rfl⟩ := bind_ok3 h
    obtain rfl := idx0 hy
    simp only [Binary.instr]
    cases t <;> cases w <;> simp only [Bridge.toCoreNarrow] at hp <;> cases hp <;>
      simp only [Binary.storeSCode, Binary.opt, pure_bind, Bridge.toCoreIntKind]
    · exact mem_instr (op := 0x3A) .rx3A hoff ha
    · exact mem_instr (op := 0x3B) .rx3B hoff ha
    · exact mem_instr (op := 0x3C) .rx3C hoff ha
    · exact mem_instr (op := 0x3D) .rx3D hoff ha
    · exact mem_instr (op := 0x3E) .rx3E hoff ha
  | .memorySize x, hf, ci, h => by
    simp only [Frag.instr, beq_iff_eq] at hf
    subst hf
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    obtain rfl := idx0 hy
    refine ⟨[0x3F, 0x00], ?_, .memorySize .zero⟩
    simp only [Binary.instr]
    have hz : uleb 0 = [0x00] := by rw [Binary.uleb]; rfl
    have := emits_bind (emits_byte 0x3F) (emits_u32 (n := 0) "memory index" (by decide))
    rw [hz] at this
    exact this
  | .memoryGrow x, hf, ci, h => by
    simp only [Frag.instr, beq_iff_eq] at hf
    subst hf
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    obtain rfl := idx0 hy
    refine ⟨[0x40, 0x00], ?_, .memoryGrow .zero⟩
    simp only [Binary.instr]
    have hz : uleb 0 = [0x00] := by rw [Binary.uleb]; rfl
    have := emits_bind (emits_byte 0x40) (emits_u32 (n := 0) "memory index" (by decide))
    rw [hz] at this
    exact this
  | .select none, _, ci, h => by
    cases h; exact ⟨[0x1B], by simp only [Binary.instr]; exact emits_byte 0x1B, .plain .rx1B⟩
  | .i32WrapI64, _, ci, h => by
    cases h; exact ⟨[0xA7], by simp only [Binary.instr]; exact emits_byte 0xA7, .plain .rxA7⟩
  | .i64ExtendI32 .signed, _, ci, h => by
    cases h; exact ⟨[0xAC], by simp only [Binary.instr]; exact emits_byte 0xAC, .plain .rxAC⟩
  | .i64ExtendI32 .unsigned, _, ci, h => by
    cases h; exact ⟨[0xAD], by simp only [Binary.instr]; exact emits_byte 0xAD, .plain .rxAD⟩
  | .f32DemoteF64, _, ci, h => by
    cases h; exact ⟨[0xB6], by simp only [Binary.instr]; exact emits_byte 0xB6, .plain .rxB6⟩
  | .f64PromoteF32, _, ci, h => by
    cases h; exact ⟨[0xBB], by simp only [Binary.instr]; exact emits_byte 0xBB, .plain .rxBB⟩
  | .nop, _, ci, h => by
    cases h; exact ⟨[0x01], emits_byte 0x01, .plain .rx01⟩
  | .unreachable, _, ci, h => by
    cases h; exact ⟨[0x00], emits_byte 0x00, .plain .rx00⟩
  | .drop, _, ci, h => by
    cases h; exact ⟨[0x1A], emits_byte 0x1A, .plain .rx1A⟩
  | .return, _, ci, h => by
    cases h; exact ⟨[0x0F], emits_byte 0x0F, .plain .rx0F⟩
  | .const (.i32 b), _, ci, h => by
    cases h
    obtain ⟨he, hg⟩ := const_case (N := 32) (w := "i32 constant") (by decide) b.toNat_lt
    refine ⟨_, ?_, Silmaril.Wasm.Binary.Core.Instr.i32Const (toBitVec_ofNat32 b ▸ hg)⟩
    simp only [Binary.instr]; exact emits_bind (emits_byte 0x41) he
  | .const (.i64 b), _, ci, h => by
    cases h
    obtain ⟨he, hg⟩ := const_case (N := 64) (w := "i64 constant") (by decide) b.toNat_lt
    refine ⟨_, ?_, Silmaril.Wasm.Binary.Core.Instr.i64Const (toBitVec_ofNat64 b ▸ hg)⟩
    simp only [Binary.instr]; exact emits_bind (emits_byte 0x42) he
  | .const (.f32 b), _, ci, h => by
    cases h
    refine ⟨_, ?_, Silmaril.Wasm.Binary.Core.Instr.f32Const
      (toBitVec_ofNat32 b ▸ float_case (N := 32) (n := 4) rfl b.toNat_lt (by norm_num))⟩
    simp only [Binary.instr]; exact emits_bind (emits_byte 0x43) (emits_bytes _)
  | .const (.f64 b), _, ci, h => by
    cases h
    refine ⟨_, ?_, Silmaril.Wasm.Binary.Core.Instr.f64Const
      (toBitVec_ofNat64 b ▸ float_case (N := 64) (n := 8) rfl b.toNat_lt (by norm_num))⟩
    simp only [Binary.instr]; exact emits_bind (emits_byte 0x44) (emits_bytes _)
  | .binOp op, _, ci, h => by
    cases h
    have he : Emits (Binary.instr (.binOp op)) [(Binary.binOpCode op).toUInt8] := by
      simp only [Binary.instr]; exact emits_byte _
    exact ⟨_, he, Bridge.binOp_encodes (instrBytes_of_emits he)⟩
  | .unOp op, hf, ci, h => by
    have he : ∃ b, Emits (Binary.instr (.unOp op)) b := by
      simp only [Binary.instr]
      cases hc : Binary.unOpCode op with
      | none =>
        simp [Frag.instr, hc] at hf
      | some c =>
        cases c with
        | inl c => exact ⟨_, emits_byte c⟩
        | inr c => exact ⟨_, emits_bind (emits_byte 0xFC) (emits_byte c)⟩
    obtain ⟨b, he⟩ := he
    exact ⟨b, he, Bridge.unOp_encodes (instrBytes_of_emits he) h⟩
  | .tryTable _ _ _ _, hf, _, _
  | .«try» _ _ _ _ _, hf, _, _
  | .throw _, hf, _, _
  | .throwRef, hf, _, _
  | .contNew _, hf, _, _
  | .contBind _ _, hf, _, _
  | .suspend _, hf, _, _
  | .resume _ _, hf, _, _
  | .resumeThrow _ _ _, hf, _, _
  | .resumeThrowRef _ _, hf, _, _
  | .switch _ _, hf, _, _
  | .brOnNull _, hf, _, _
  | .brOnNonNull _, hf, _, _
  | .brOnCast _ _ _, hf, _, _
  | .brOnCastFail _ _ _, hf, _, _
  | .brOnCastDescEq _ _ _, hf, _, _
  | .brOnCastDescEqFail _ _ _, hf, _, _
  | .callRef _, hf, _, _
  | .callIndirect _ _, hf, _, _
  | .returnCallRef _, hf, _, _
  | .returnCallIndirect _ _, hf, _, _
  | .select (some _), hf, _, _
  | .atomic _ _ _, hf, _, _
  | .atomicFence, hf, _, _
  | .memoryFill _, hf, _, _
  | .memoryCopy _ _, hf, _, _
  | .memoryInit _ _, hf, _, _
  | .dataDrop _, hf, _, _
  | .tableGet _, hf, _, _
  | .tableSet _, hf, _, _
  | .tableSize _, hf, _, _
  | .tableGrow _, hf, _, _
  | .tableFill _, hf, _, _
  | .tableCopy _ _, hf, _, _
  | .tableInit _ _, hf, _, _
  | .elemDrop _, hf, _, _
  | .refNull _, hf, _, _
  | .refFunc _, hf, _, _
  | .refIsNull, hf, _, _
  | .refAsNonNull, hf, _, _
  | .refEq, hf, _, _
  | .refTest _, hf, _, _
  | .refCast _, hf, _, _
  | .refCastDescEq _, hf, _, _
  | .refGetDesc _, hf, _, _
  | .structNew _, hf, _, _
  | .structNewDefault _, hf, _, _
  | .structNewDesc _, hf, _, _
  | .structNewDefaultDesc _, hf, _, _
  | .structGet _ _ _, hf, _, _
  | .structSet _ _, hf, _, _
  | .arrayNew _, hf, _, _
  | .arrayNewDefault _, hf, _, _
  | .arrayNewFixed _ _, hf, _, _
  | .arrayNewData _ _, hf, _, _
  | .arrayNewElem _ _, hf, _, _
  | .arrayGet _ _, hf, _, _
  | .arraySet _, hf, _, _
  | .arrayLen, hf, _, _
  | .arrayFill _, hf, _, _
  | .arrayCopy _ _, hf, _, _
  | .arrayInitData _ _, hf, _, _
  | .arrayInitElem _ _, hf, _, _
  | .refI31, hf, _, _
  | .i31Get _, hf, _, _
  | .add128, hf, _, _
  | .sub128, hf, _, _
  | .mulWide _, hf, _, _
  | .vecConst _, hf, _, _
  | .vecUnOp _, hf, _, _
  | .vecBinOp _, hf, _, _
  | .vecTest _, hf, _, _
  | .vecShift _, hf, _, _
  | .vecBitmask _, hf, _, _
  | .vecTernOp _, hf, _, _
  | .vecBitselect, hf, _, _
  | .vecLoad _ _ _, hf, _, _
  | .vecStore _ _, hf, _, _
  | .vecLoadLane _ _ _ _, hf, _, _
  | .vecStoreLane _ _ _ _, hf, _, _
  | .vecLoadSplat _ _ _, hf, _, _
  | .vecExtract _ _ _, hf, _, _
  | .vecReplace _ _, hf, _, _
  | .vecSplat _, hf, _, _
  | .vecShuffle _, hf, _, _
  | .externConvertAny, hf, _, _
  | .anyConvertExtern, hf, _, _
  | .hinted _ _, hf, _, _
  | .ifAnnotation _ _ _, hf, _, _
  | .sugar _ _ _, hf, _, _ => by simp [Frag.instr] at hf

theorem list_core {F : Forms} : ∀ (l : List BInstr), Frag.list l = true →
    ∀ {is : List Silmaril.Wasm.Instr}, Bridge.toCoreInstrs l = .ok is →
      ∃ b, Emits (Binary.instrs l) b ∧ Silmaril.Wasm.Binary.Core.Instrs F b is
  | [], _, is, h => by
    cases h
    exact ⟨[], by simp only [Binary.instrs]; exact emits_pure, .nil⟩
  | i :: l, hf, is, h => by
    simp only [Frag.list, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstrs] at h
    obtain ⟨ci, cs, hi, hl, rfl⟩ := bind_ok2 h
    obtain ⟨b₁, he₁, hg₁⟩ := instr_core i hf.1 hi
    obtain ⟨b₂, he₂, hg₂⟩ := list_core l hf.2 hl
    exact ⟨b₁ ++ b₂, by simp only [Binary.instrs]; exact emits_bind he₁ he₂, .cons hg₁ hg₂⟩

end

theorem expr_core {F : Silmaril.Wasm.Binary.Core.Forms} {l : List BInstr} (hf : Frag.list l = true)
    {is : List Silmaril.Wasm.Instr} (h : Bridge.toCoreInstrs l = .ok is) :
    ∃ b, Emits (Binary.expr l) b ∧ Silmaril.Wasm.Binary.Core.Expr F b is := by
  obtain ⟨b, he, hg⟩ := list_core (F := F) l hf h
  exact ⟨b ++ [0x0B], by unfold Binary.expr; exact emits_bind he (emits_byte 0x0B), .mk hg⟩

/-! ## Extended encoding forms: any memory index and 64-bit offsets -/

theorem uleb_U64 {n : Nat} (h : n < 2 ^ 64) : Silmaril.Wasm.Binary.U64 (uleb n) n := by
  rw [Bridge.uleb_eq_encU]; exact Silmaril.Wasm.Binaryen.Exe.encU_sound h

theorem memarg_caseM {F : Silmaril.Wasm.Binary.Core.Forms} (hF : MemForms F) {mem : Nat}
    {x : Silmaril.Wasm.MemIdx} {m : MemArg} {ao : Silmaril.Wasm.MemArg} {w : String}
    (hx : Bridge.toCoreIdx w mem = .ok x) (h : Bridge.toCoreMemArg m = .ok ao) :
    ∃ b, Emits (Binary.memArg m mem) b ∧ Silmaril.Wasm.Binary.Core.Memarg F b (x, ao) := by
  unfold Bridge.toCoreMemArg at h
  simp only at h
  split at h
  · rename_i hc
    obtain ⟨off, hoffr, rfl⟩ := bind_ok1 h
    unfold Bridge.toCoreFin at hoffr
    split at hoffr
    · rename_i hoff
      cases hoffr
      have he : Nat.log2 m.align < 64 := hc.2.2
      have hcond : (m.align ≠ 0 && 2 ^ Nat.log2 m.align == m.align) = true := by
        simp [hc.1, hc.2.1]
      have hO : Silmaril.Wasm.Binary.Core.Offset F (uleb m.offset) ⟨m.offset, hoff⟩ :=
        .u64 hF.2.1 (uleb_U64 hoff)
      by_cases hm0 : mem = 0
      · subst hm0
        obtain rfl := idx0 hx
        refine ⟨uleb (Nat.log2 m.align) ++ uleb m.offset, ?_, .mem0 (Bridge.uleb_U32 (by omega))
          (by simpa using he) hO⟩
        simp only [Binary.memArg, hcond, ↓reduceIte]
        rw [ite_eq_left_of_eq_true _ _ (by decide)]
        exact emits_bind (emits_u32 _ (by omega)) (emits_u64 _ hoff)
      · obtain ⟨hex, hix⟩ := idx_case (w' := "memory index") hx
        refine ⟨uleb (Nat.log2 m.align + 64) ++ uleb mem ++ uleb m.offset, ?_,
          .memIdx hF.1 (Bridge.uleb_U32 (by omega)) (by omega) (by omega) (by simp) hix hO⟩
        simp only [Binary.memArg, hcond, ↓reduceIte]
        rw [ite_eq_right_of_eq_false _ _ (by simpa using hm0)]
        simpa [List.append_assoc] using
          emits_bind (emits_u32 _ (by omega)) (emits_bind hex (emits_u64 _ hoff))
    · cases hoffr
  · cases h

theorem mem_instrM {F : Silmaril.Wasm.Binary.Core.Forms} {op : UInt8}
    {mk : Silmaril.Wasm.MemIdx → Silmaril.Wasm.MemArg → Silmaril.Wasm.Instr} {m : MemArg}
    {mem : Nat} {x : Silmaril.Wasm.MemIdx} {ao : Silmaril.Wasm.MemArg}
    (hop : Silmaril.Wasm.Binary.Core.MemOp op mk)
    (hm : ∃ b, Emits (Binary.memArg m mem) b ∧ Silmaril.Wasm.Binary.Core.Memarg F b (x, ao)) :
    ∃ b, Emits (do Binary.byte op.toNat; Binary.memArg m mem) b ∧
      Silmaril.Wasm.Binary.Core.Instr F b (mk x ao) := by
  obtain ⟨b, he, hg⟩ := hm
  refine ⟨[op] ++ b, ?_, .mem hop hg⟩
  have := emits_bind (emits_byte op.toNat) he
  simpa using this

open Silmaril.Wasm.Binary.Core in
mutual

theorem instr_coreM {F : Forms} (hF : MemForms F) : ∀ (i : BInstr), FragM.instr i = true →
    ∀ {ci : Silmaril.Wasm.Instr}, Bridge.toCoreInstr i = .ok ci →
      ∃ b, Emits (Binary.instr i) b ∧ Silmaril.Wasm.Binary.Core.Instr F b ci
  | .block () bt body, hf, ci, h => by
    simp only [FragM.instr, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstr] at h
    obtain ⟨t, is, ht, hb, rfl⟩ := bind_ok2 h
    obtain ⟨bt', het, hgt⟩ := bt_case (F := F) hf.1 ht
    obtain ⟨bb, heb, hgb⟩ := list_coreM hF body hf.2 hb
    refine ⟨[0x02] ++ bt' ++ bb ++ [0x0B], ?_, .block hgt hgb⟩
    simp only [Binary.instr]
    simpa [List.append_assoc] using
      emits_bind (emits_byte 0x02) (emits_bind het (emits_bind heb (emits_byte 0x0B)))
  | .loop () bt body, hf, ci, h => by
    simp only [FragM.instr, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstr] at h
    obtain ⟨t, is, ht, hb, rfl⟩ := bind_ok2 h
    obtain ⟨bt', het, hgt⟩ := bt_case (F := F) hf.1 ht
    obtain ⟨bb, heb, hgb⟩ := list_coreM hF body hf.2 hb
    refine ⟨[0x03] ++ bt' ++ bb ++ [0x0B], ?_, .loop hgt hgb⟩
    simp only [Binary.instr]
    simpa [List.append_assoc] using
      emits_bind (emits_byte 0x03) (emits_bind het (emits_bind heb (emits_byte 0x0B)))
  | .if () bt th el, hf, ci, h => by
    simp only [FragM.instr, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstr] at h
    obtain ⟨t, is₁, is₂, ht, h1, h2, rfl⟩ := bind_ok3 h
    obtain ⟨bt', het, hgt⟩ := bt_case (F := F) hf.1.1 ht
    obtain ⟨b₁, he₁, hg₁⟩ := list_coreM hF th hf.1.2 h1
    obtain ⟨b₂, he₂, hg₂⟩ := list_coreM hF el hf.2 h2
    cases el with
    | nil =>
      simp only [Bridge.toCoreInstrs] at h2
      cases h2
      refine ⟨[0x04] ++ bt' ++ b₁ ++ [0x0B], ?_, .if_ hgt hg₁⟩
      simp only [Binary.instr, List.isEmpty_nil, ↓reduceIte]
      simpa [List.append_assoc] using
        emits_bind (emits_byte 0x04) (emits_bind het (emits_bind he₁
          (emits_bind emits_pure (emits_byte 0x0B))))
    | cons j js =>
      refine ⟨[0x04] ++ bt' ++ b₁ ++ [0x05] ++ b₂ ++ [0x0B], ?_, .ifElse hgt hg₁ hg₂⟩
      simp only [Binary.instr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      simpa [List.append_assoc] using
        emits_bind (emits_byte 0x04) (emits_bind het (emits_bind he₁
          (emits_bind (emits_bind (emits_byte 0x05) he₂) (emits_byte 0x0B))))
  | .load mem m t, _, ci, h => by
    obtain ⟨y, a, hy, ha, rfl⟩ := bind_ok2 h
    have hm := memarg_caseM (F := F) hF hy ha
    simp only [Binary.instr]
    cases t
    · exact mem_instrM (op := 0x28) .rx28 hm
    · exact mem_instrM (op := 0x29) .rx29 hm
    · exact mem_instrM (op := 0x2A) .rx2A hm
    · exact mem_instrM (op := 0x2B) .rx2B hm
  | .store mem m t, _, ci, h => by
    obtain ⟨y, a, hy, ha, rfl⟩ := bind_ok2 h
    have hm := memarg_caseM (F := F) hF hy ha
    simp only [Binary.instr]
    cases t
    · exact mem_instrM (op := 0x36) .rx36 hm
    · exact mem_instrM (op := 0x37) .rx37 hm
    · exact mem_instrM (op := 0x38) .rx38 hm
    · exact mem_instrM (op := 0x39) .rx39 hm
  | .loadS mem m t w sg, _, ci, h => by
    obtain ⟨y, a, p, hy, ha, hp, rfl⟩ := bind_ok3 h
    have hm := memarg_caseM (F := F) hF hy ha
    simp only [Binary.instr]
    cases t <;> cases w <;> cases sg <;> simp only [Bridge.toCoreNarrow] at hp <;> cases hp <;>
      simp only [Binary.loadSCode, Binary.opt, pure_bind, Bridge.toCoreIntKind, Bridge.toCoreSign]
    · exact mem_instrM (op := 0x2C) .rx2C hm
    · exact mem_instrM (op := 0x2D) .rx2D hm
    · exact mem_instrM (op := 0x2E) .rx2E hm
    · exact mem_instrM (op := 0x2F) .rx2F hm
    · exact mem_instrM (op := 0x30) .rx30 hm
    · exact mem_instrM (op := 0x31) .rx31 hm
    · exact mem_instrM (op := 0x32) .rx32 hm
    · exact mem_instrM (op := 0x33) .rx33 hm
    · exact mem_instrM (op := 0x34) .rx34 hm
    · exact mem_instrM (op := 0x35) .rx35 hm
  | .storeS mem m t w, _, ci, h => by
    obtain ⟨y, a, p, hy, ha, hp, rfl⟩ := bind_ok3 h
    have hm := memarg_caseM (F := F) hF hy ha
    simp only [Binary.instr]
    cases t <;> cases w <;> simp only [Bridge.toCoreNarrow] at hp <;> cases hp <;>
      simp only [Binary.storeSCode, Binary.opt, pure_bind, Bridge.toCoreIntKind]
    · exact mem_instrM (op := 0x3A) .rx3A hm
    · exact mem_instrM (op := 0x3B) .rx3B hm
    · exact mem_instrM (op := 0x3C) .rx3C hm
    · exact mem_instrM (op := 0x3D) .rx3D hm
    · exact mem_instrM (op := 0x3E) .rx3E hm
  | .memorySize x, _, ci, h => by
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    obtain ⟨he, hi⟩ := idx_case (w' := "memory index") hy
    exact ⟨_, by simp only [Binary.instr]; exact emits_bind (emits_byte 0x3F) he,
      .memorySize (.idx hF.2.2 hi)⟩
  | .memoryGrow x, _, ci, h => by
    obtain ⟨y, hy, rfl⟩ := bind_ok1 h
    obtain ⟨he, hi⟩ := idx_case (w' := "memory index") hy
    exact ⟨_, by simp only [Binary.instr]; exact emits_bind (emits_byte 0x40) he,
      .memoryGrow (.idx hF.2.2 hi)⟩
  | .tryTable _ _ _ _, hf, _, h => instr_core _ hf h
  | .«try» _ _ _ _ _, hf, _, h => instr_core _ hf h
  | .unreachable, hf, _, h => instr_core _ hf h
  | .nop, hf, _, h => instr_core _ hf h
  | .throw _, hf, _, h => instr_core _ hf h
  | .throwRef, hf, _, h => instr_core _ hf h
  | .contNew _, hf, _, h => instr_core _ hf h
  | .contBind _ _, hf, _, h => instr_core _ hf h
  | .suspend _, hf, _, h => instr_core _ hf h
  | .resume _ _, hf, _, h => instr_core _ hf h
  | .resumeThrow _ _ _, hf, _, h => instr_core _ hf h
  | .resumeThrowRef _ _, hf, _, h => instr_core _ hf h
  | .switch _ _, hf, _, h => instr_core _ hf h
  | .br _, hf, _, h => instr_core _ hf h
  | .brIf _, hf, _, h => instr_core _ hf h
  | .brTable _ _, hf, _, h => instr_core _ hf h
  | .brOnNull _, hf, _, h => instr_core _ hf h
  | .brOnNonNull _, hf, _, h => instr_core _ hf h
  | .brOnCast _ _ _, hf, _, h => instr_core _ hf h
  | .brOnCastFail _ _ _, hf, _, h => instr_core _ hf h
  | .brOnCastDescEq _ _ _, hf, _, h => instr_core _ hf h
  | .brOnCastDescEqFail _ _ _, hf, _, h => instr_core _ hf h
  | .«return», hf, _, h => instr_core _ hf h
  | .call _, hf, _, h => instr_core _ hf h
  | .callRef _, hf, _, h => instr_core _ hf h
  | .callIndirect _ _, hf, _, h => instr_core _ hf h
  | .returnCall _, hf, _, h => instr_core _ hf h
  | .returnCallRef _, hf, _, h => instr_core _ hf h
  | .returnCallIndirect _ _, hf, _, h => instr_core _ hf h
  | .drop, hf, _, h => instr_core _ hf h
  | .select _, hf, _, h => instr_core _ hf h
  | .localGet _, hf, _, h => instr_core _ hf h
  | .localSet _, hf, _, h => instr_core _ hf h
  | .localTee _, hf, _, h => instr_core _ hf h
  | .globalGet _, hf, _, h => instr_core _ hf h
  | .globalSet _, hf, _, h => instr_core _ hf h
  | .atomic _ _ _, hf, _, h => instr_core _ hf h
  | .atomicFence, hf, _, h => instr_core _ hf h
  | .memoryFill _, hf, _, h => instr_core _ hf h
  | .memoryCopy _ _, hf, _, h => instr_core _ hf h
  | .memoryInit _ _, hf, _, h => instr_core _ hf h
  | .dataDrop _, hf, _, h => instr_core _ hf h
  | .tableGet _, hf, _, h => instr_core _ hf h
  | .tableSet _, hf, _, h => instr_core _ hf h
  | .tableSize _, hf, _, h => instr_core _ hf h
  | .tableGrow _, hf, _, h => instr_core _ hf h
  | .tableFill _, hf, _, h => instr_core _ hf h
  | .tableCopy _ _, hf, _, h => instr_core _ hf h
  | .tableInit _ _, hf, _, h => instr_core _ hf h
  | .elemDrop _, hf, _, h => instr_core _ hf h
  | .refNull _, hf, _, h => instr_core _ hf h
  | .refFunc _, hf, _, h => instr_core _ hf h
  | .refIsNull, hf, _, h => instr_core _ hf h
  | .refAsNonNull, hf, _, h => instr_core _ hf h
  | .refEq, hf, _, h => instr_core _ hf h
  | .refTest _, hf, _, h => instr_core _ hf h
  | .refCast _, hf, _, h => instr_core _ hf h
  | .refCastDescEq _, hf, _, h => instr_core _ hf h
  | .refGetDesc _, hf, _, h => instr_core _ hf h
  | .structNew _, hf, _, h => instr_core _ hf h
  | .structNewDefault _, hf, _, h => instr_core _ hf h
  | .structNewDesc _, hf, _, h => instr_core _ hf h
  | .structNewDefaultDesc _, hf, _, h => instr_core _ hf h
  | .structGet _ _ _, hf, _, h => instr_core _ hf h
  | .structSet _ _, hf, _, h => instr_core _ hf h
  | .arrayNew _, hf, _, h => instr_core _ hf h
  | .arrayNewDefault _, hf, _, h => instr_core _ hf h
  | .arrayNewFixed _ _, hf, _, h => instr_core _ hf h
  | .arrayNewData _ _, hf, _, h => instr_core _ hf h
  | .arrayNewElem _ _, hf, _, h => instr_core _ hf h
  | .arrayGet _ _, hf, _, h => instr_core _ hf h
  | .arraySet _, hf, _, h => instr_core _ hf h
  | .arrayLen, hf, _, h => instr_core _ hf h
  | .arrayFill _, hf, _, h => instr_core _ hf h
  | .arrayCopy _ _, hf, _, h => instr_core _ hf h
  | .arrayInitData _ _, hf, _, h => instr_core _ hf h
  | .arrayInitElem _ _, hf, _, h => instr_core _ hf h
  | .refI31, hf, _, h => instr_core _ hf h
  | .i31Get _, hf, _, h => instr_core _ hf h
  | .const _, hf, _, h => instr_core _ hf h
  | .binOp _, hf, _, h => instr_core _ hf h
  | .unOp _, hf, _, h => instr_core _ hf h
  | .add128, hf, _, h => instr_core _ hf h
  | .sub128, hf, _, h => instr_core _ hf h
  | .mulWide _, hf, _, h => instr_core _ hf h
  | .vecConst _, hf, _, h => instr_core _ hf h
  | .vecUnOp _, hf, _, h => instr_core _ hf h
  | .vecBinOp _, hf, _, h => instr_core _ hf h
  | .vecTest _, hf, _, h => instr_core _ hf h
  | .vecShift _, hf, _, h => instr_core _ hf h
  | .vecBitmask _, hf, _, h => instr_core _ hf h
  | .vecTernOp _, hf, _, h => instr_core _ hf h
  | .vecBitselect, hf, _, h => instr_core _ hf h
  | .vecLoad _ _ _, hf, _, h => instr_core _ hf h
  | .vecStore _ _, hf, _, h => instr_core _ hf h
  | .vecLoadLane _ _ _ _, hf, _, h => instr_core _ hf h
  | .vecStoreLane _ _ _ _, hf, _, h => instr_core _ hf h
  | .vecLoadSplat _ _ _, hf, _, h => instr_core _ hf h
  | .vecExtract _ _ _, hf, _, h => instr_core _ hf h
  | .vecReplace _ _, hf, _, h => instr_core _ hf h
  | .vecSplat _, hf, _, h => instr_core _ hf h
  | .vecShuffle _, hf, _, h => instr_core _ hf h
  | .i32WrapI64, hf, _, h => instr_core _ hf h
  | .i64ExtendI32 _, hf, _, h => instr_core _ hf h
  | .f32DemoteF64, hf, _, h => instr_core _ hf h
  | .f64PromoteF32, hf, _, h => instr_core _ hf h
  | .externConvertAny, hf, _, h => instr_core _ hf h
  | .anyConvertExtern, hf, _, h => instr_core _ hf h
  | .hinted _ _, hf, _, h => instr_core _ hf h
  | .ifAnnotation _ _ _, hf, _, h => instr_core _ hf h
  | .sugar _ _ _, hf, _, h => instr_core _ hf h

theorem list_coreM {F : Forms} (hF : MemForms F) : ∀ (l : List BInstr), FragM.list l = true →
    ∀ {is : List Silmaril.Wasm.Instr}, Bridge.toCoreInstrs l = .ok is →
      ∃ b, Emits (Binary.instrs l) b ∧ Silmaril.Wasm.Binary.Core.Instrs F b is
  | [], _, is, h => by
    cases h
    exact ⟨[], by simp only [Binary.instrs]; exact emits_pure, .nil⟩
  | i :: l, hf, is, h => by
    simp only [FragM.list, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstrs] at h
    obtain ⟨ci, cs, hi, hl, rfl⟩ := bind_ok2 h
    obtain ⟨b₁, he₁, hg₁⟩ := instr_coreM hF i hf.1 hi
    obtain ⟨b₂, he₂, hg₂⟩ := list_coreM hF l hf.2 hl
    exact ⟨b₁ ++ b₂, by simp only [Binary.instrs]; exact emits_bind he₁ he₂, .cons hg₁ hg₂⟩

end

theorem expr_coreM {F : Silmaril.Wasm.Binary.Core.Forms} (hF : MemForms F) {l : List BInstr}
    (hf : FragM.list l = true) {is : List Silmaril.Wasm.Instr}
    (h : Bridge.toCoreInstrs l = .ok is) :
    ∃ b, Emits (Binary.expr l) b ∧ Silmaril.Wasm.Binary.Core.Expr F b is := by
  obtain ⟨b, he, hg⟩ := list_coreM hF l hf h
  exact ⟨b ++ [0x0B], by unfold Binary.expr; exact emits_bind he (emits_byte 0x0B), .mk hg⟩

/-! ## Per-body facts for writer frames -/

mutual

theorem frag_attach : ∀ (i : BInstr), Frag.instr i = true → ∀ (n : Nat),
    Target.attachInstr [] i n = (i, (Target.attachInstr [] i n).2)
  | .block l bt b, hf, n => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    have := frag_attachList b hf.2 (n + 1)
    simp only [Target.attachInstr, Target.hintAt, List.find?_nil, Option.map_none]
    rw [this]
  | .loop l bt b, hf, n => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    have := frag_attachList b hf.2 (n + 1)
    simp only [Target.attachInstr, Target.hintAt, List.find?_nil, Option.map_none]
    rw [this]
  | .if l bt t e, hf, n => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    have h1 := frag_attachList t hf.1.2 (n + 1)
    have h2 := frag_attachList e hf.2 (Target.attachList [] t (n + 1)).2
    simp only [Target.attachInstr, Target.hintAt, List.find?_nil, Option.map_none]
    rw [h1, h2]
  | .unreachable, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .nop, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .br _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .brIf _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .brTable _ _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .«return», _, k => by simp [Target.attachInstr, Target.hintAt]
  | .call _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .returnCall _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .drop, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .select _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .localGet _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .localSet _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .localTee _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .globalGet _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .globalSet _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .load _ _ _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .loadS _ _ _ _ _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .store _ _ _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .storeS _ _ _ _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .memorySize _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .memoryGrow _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .const _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .binOp _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .unOp _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .i32WrapI64, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .i64ExtendI32 _, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .f32DemoteF64, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .f64PromoteF32, _, k => by simp [Target.attachInstr, Target.hintAt]
  | .tryTable _ _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .«try» _ _ _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .throw _, hf, _ => by simp [Frag.instr] at hf
  | .throwRef, hf, _ => by simp [Frag.instr] at hf
  | .contNew _, hf, _ => by simp [Frag.instr] at hf
  | .contBind _ _, hf, _ => by simp [Frag.instr] at hf
  | .suspend _, hf, _ => by simp [Frag.instr] at hf
  | .resume _ _, hf, _ => by simp [Frag.instr] at hf
  | .resumeThrow _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .resumeThrowRef _ _, hf, _ => by simp [Frag.instr] at hf
  | .switch _ _, hf, _ => by simp [Frag.instr] at hf
  | .brOnNull _, hf, _ => by simp [Frag.instr] at hf
  | .brOnNonNull _, hf, _ => by simp [Frag.instr] at hf
  | .brOnCast _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .brOnCastFail _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .brOnCastDescEq _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .brOnCastDescEqFail _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .callRef _, hf, _ => by simp [Frag.instr] at hf
  | .callIndirect _ _, hf, _ => by simp [Frag.instr] at hf
  | .returnCallRef _, hf, _ => by simp [Frag.instr] at hf
  | .returnCallIndirect _ _, hf, _ => by simp [Frag.instr] at hf
  | .atomic _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .atomicFence, hf, _ => by simp [Frag.instr] at hf
  | .memoryFill _, hf, _ => by simp [Frag.instr] at hf
  | .memoryCopy _ _, hf, _ => by simp [Frag.instr] at hf
  | .memoryInit _ _, hf, _ => by simp [Frag.instr] at hf
  | .dataDrop _, hf, _ => by simp [Frag.instr] at hf
  | .tableGet _, hf, _ => by simp [Frag.instr] at hf
  | .tableSet _, hf, _ => by simp [Frag.instr] at hf
  | .tableSize _, hf, _ => by simp [Frag.instr] at hf
  | .tableGrow _, hf, _ => by simp [Frag.instr] at hf
  | .tableFill _, hf, _ => by simp [Frag.instr] at hf
  | .tableCopy _ _, hf, _ => by simp [Frag.instr] at hf
  | .tableInit _ _, hf, _ => by simp [Frag.instr] at hf
  | .elemDrop _, hf, _ => by simp [Frag.instr] at hf
  | .refNull _, hf, _ => by simp [Frag.instr] at hf
  | .refFunc _, hf, _ => by simp [Frag.instr] at hf
  | .refIsNull, hf, _ => by simp [Frag.instr] at hf
  | .refAsNonNull, hf, _ => by simp [Frag.instr] at hf
  | .refEq, hf, _ => by simp [Frag.instr] at hf
  | .refTest _, hf, _ => by simp [Frag.instr] at hf
  | .refCast _, hf, _ => by simp [Frag.instr] at hf
  | .refCastDescEq _, hf, _ => by simp [Frag.instr] at hf
  | .refGetDesc _, hf, _ => by simp [Frag.instr] at hf
  | .structNew _, hf, _ => by simp [Frag.instr] at hf
  | .structNewDefault _, hf, _ => by simp [Frag.instr] at hf
  | .structNewDesc _, hf, _ => by simp [Frag.instr] at hf
  | .structNewDefaultDesc _, hf, _ => by simp [Frag.instr] at hf
  | .structGet _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .structSet _ _, hf, _ => by simp [Frag.instr] at hf
  | .arrayNew _, hf, _ => by simp [Frag.instr] at hf
  | .arrayNewDefault _, hf, _ => by simp [Frag.instr] at hf
  | .arrayNewFixed _ _, hf, _ => by simp [Frag.instr] at hf
  | .arrayNewData _ _, hf, _ => by simp [Frag.instr] at hf
  | .arrayNewElem _ _, hf, _ => by simp [Frag.instr] at hf
  | .arrayGet _ _, hf, _ => by simp [Frag.instr] at hf
  | .arraySet _, hf, _ => by simp [Frag.instr] at hf
  | .arrayLen, hf, _ => by simp [Frag.instr] at hf
  | .arrayFill _, hf, _ => by simp [Frag.instr] at hf
  | .arrayCopy _ _, hf, _ => by simp [Frag.instr] at hf
  | .arrayInitData _ _, hf, _ => by simp [Frag.instr] at hf
  | .arrayInitElem _ _, hf, _ => by simp [Frag.instr] at hf
  | .refI31, hf, _ => by simp [Frag.instr] at hf
  | .i31Get _, hf, _ => by simp [Frag.instr] at hf
  | .add128, hf, _ => by simp [Frag.instr] at hf
  | .sub128, hf, _ => by simp [Frag.instr] at hf
  | .mulWide _, hf, _ => by simp [Frag.instr] at hf
  | .vecConst _, hf, _ => by simp [Frag.instr] at hf
  | .vecUnOp _, hf, _ => by simp [Frag.instr] at hf
  | .vecBinOp _, hf, _ => by simp [Frag.instr] at hf
  | .vecTest _, hf, _ => by simp [Frag.instr] at hf
  | .vecShift _, hf, _ => by simp [Frag.instr] at hf
  | .vecBitmask _, hf, _ => by simp [Frag.instr] at hf
  | .vecTernOp _, hf, _ => by simp [Frag.instr] at hf
  | .vecBitselect, hf, _ => by simp [Frag.instr] at hf
  | .vecLoad _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .vecStore _ _, hf, _ => by simp [Frag.instr] at hf
  | .vecLoadLane _ _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .vecStoreLane _ _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .vecLoadSplat _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .vecExtract _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .vecReplace _ _, hf, _ => by simp [Frag.instr] at hf
  | .vecSplat _, hf, _ => by simp [Frag.instr] at hf
  | .vecShuffle _, hf, _ => by simp [Frag.instr] at hf
  | .externConvertAny, hf, _ => by simp [Frag.instr] at hf
  | .anyConvertExtern, hf, _ => by simp [Frag.instr] at hf
  | .hinted _ _, hf, _ => by simp [Frag.instr] at hf
  | .ifAnnotation _ _ _, hf, _ => by simp [Frag.instr] at hf
  | .sugar _ _ _, hf, _ => by simp [Frag.instr] at hf

theorem frag_attachList : ∀ (l : List BInstr), Frag.list l = true → ∀ (n : Nat),
    Target.attachList [] l n = (l, (Target.attachList [] l n).2)
  | [], _, n => rfl
  | i :: l, hf, n => by
    simp only [Frag.list, Bool.and_eq_true] at hf
    have h1 := frag_attach i hf.1 n
    have h2 := frag_attachList l hf.2 (Target.attachInstr [] i n).2
    simp only [Target.attachList]
    rw [h1, h2]

end

mutual

theorem frag_preorder : ∀ (i : BInstr), Frag.instr i = true →
    (Target.Instr.preorder i).any (fun | .hinted .. => true | _ => false) = false
  | .block l bt b, hf => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    simp [Target.Instr.preorder, frag_preorderList b hf.2]
  | .loop l bt b, hf => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    simp [Target.Instr.preorder, frag_preorderList b hf.2]
  | .if l bt t e, hf => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    simp [Target.Instr.preorder, frag_preorderList t hf.1.2, frag_preorderList e hf.2]
  | .unreachable, _ => by simp [Target.Instr.preorder]
  | .nop, _ => by simp [Target.Instr.preorder]
  | .br _, _ => by simp [Target.Instr.preorder]
  | .brIf _, _ => by simp [Target.Instr.preorder]
  | .brTable _ _, _ => by simp [Target.Instr.preorder]
  | .«return», _ => by simp [Target.Instr.preorder]
  | .call _, _ => by simp [Target.Instr.preorder]
  | .returnCall _, _ => by simp [Target.Instr.preorder]
  | .drop, _ => by simp [Target.Instr.preorder]
  | .select _, _ => by simp [Target.Instr.preorder]
  | .localGet _, _ => by simp [Target.Instr.preorder]
  | .localSet _, _ => by simp [Target.Instr.preorder]
  | .localTee _, _ => by simp [Target.Instr.preorder]
  | .globalGet _, _ => by simp [Target.Instr.preorder]
  | .globalSet _, _ => by simp [Target.Instr.preorder]
  | .load _ _ _, _ => by simp [Target.Instr.preorder]
  | .loadS _ _ _ _ _, _ => by simp [Target.Instr.preorder]
  | .store _ _ _, _ => by simp [Target.Instr.preorder]
  | .storeS _ _ _ _, _ => by simp [Target.Instr.preorder]
  | .memorySize _, _ => by simp [Target.Instr.preorder]
  | .memoryGrow _, _ => by simp [Target.Instr.preorder]
  | .const _, _ => by simp [Target.Instr.preorder]
  | .binOp _, _ => by simp [Target.Instr.preorder]
  | .unOp _, _ => by simp [Target.Instr.preorder]
  | .i32WrapI64, _ => by simp [Target.Instr.preorder]
  | .i64ExtendI32 _, _ => by simp [Target.Instr.preorder]
  | .f32DemoteF64, _ => by simp [Target.Instr.preorder]
  | .f64PromoteF32, _ => by simp [Target.Instr.preorder]
  | .tryTable _ _ _ _, hf => by simp [Frag.instr] at hf
  | .«try» _ _ _ _ _, hf => by simp [Frag.instr] at hf
  | .throw _, hf => by simp [Frag.instr] at hf
  | .throwRef, hf => by simp [Frag.instr] at hf
  | .contNew _, hf => by simp [Frag.instr] at hf
  | .contBind _ _, hf => by simp [Frag.instr] at hf
  | .suspend _, hf => by simp [Frag.instr] at hf
  | .resume _ _, hf => by simp [Frag.instr] at hf
  | .resumeThrow _ _ _, hf => by simp [Frag.instr] at hf
  | .resumeThrowRef _ _, hf => by simp [Frag.instr] at hf
  | .switch _ _, hf => by simp [Frag.instr] at hf
  | .brOnNull _, hf => by simp [Frag.instr] at hf
  | .brOnNonNull _, hf => by simp [Frag.instr] at hf
  | .brOnCast _ _ _, hf => by simp [Frag.instr] at hf
  | .brOnCastFail _ _ _, hf => by simp [Frag.instr] at hf
  | .brOnCastDescEq _ _ _, hf => by simp [Frag.instr] at hf
  | .brOnCastDescEqFail _ _ _, hf => by simp [Frag.instr] at hf
  | .callRef _, hf => by simp [Frag.instr] at hf
  | .callIndirect _ _, hf => by simp [Frag.instr] at hf
  | .returnCallRef _, hf => by simp [Frag.instr] at hf
  | .returnCallIndirect _ _, hf => by simp [Frag.instr] at hf
  | .atomic _ _ _, hf => by simp [Frag.instr] at hf
  | .atomicFence, hf => by simp [Frag.instr] at hf
  | .memoryFill _, hf => by simp [Frag.instr] at hf
  | .memoryCopy _ _, hf => by simp [Frag.instr] at hf
  | .memoryInit _ _, hf => by simp [Frag.instr] at hf
  | .dataDrop _, hf => by simp [Frag.instr] at hf
  | .tableGet _, hf => by simp [Frag.instr] at hf
  | .tableSet _, hf => by simp [Frag.instr] at hf
  | .tableSize _, hf => by simp [Frag.instr] at hf
  | .tableGrow _, hf => by simp [Frag.instr] at hf
  | .tableFill _, hf => by simp [Frag.instr] at hf
  | .tableCopy _ _, hf => by simp [Frag.instr] at hf
  | .tableInit _ _, hf => by simp [Frag.instr] at hf
  | .elemDrop _, hf => by simp [Frag.instr] at hf
  | .refNull _, hf => by simp [Frag.instr] at hf
  | .refFunc _, hf => by simp [Frag.instr] at hf
  | .refIsNull, hf => by simp [Frag.instr] at hf
  | .refAsNonNull, hf => by simp [Frag.instr] at hf
  | .refEq, hf => by simp [Frag.instr] at hf
  | .refTest _, hf => by simp [Frag.instr] at hf
  | .refCast _, hf => by simp [Frag.instr] at hf
  | .refCastDescEq _, hf => by simp [Frag.instr] at hf
  | .refGetDesc _, hf => by simp [Frag.instr] at hf
  | .structNew _, hf => by simp [Frag.instr] at hf
  | .structNewDefault _, hf => by simp [Frag.instr] at hf
  | .structNewDesc _, hf => by simp [Frag.instr] at hf
  | .structNewDefaultDesc _, hf => by simp [Frag.instr] at hf
  | .structGet _ _ _, hf => by simp [Frag.instr] at hf
  | .structSet _ _, hf => by simp [Frag.instr] at hf
  | .arrayNew _, hf => by simp [Frag.instr] at hf
  | .arrayNewDefault _, hf => by simp [Frag.instr] at hf
  | .arrayNewFixed _ _, hf => by simp [Frag.instr] at hf
  | .arrayNewData _ _, hf => by simp [Frag.instr] at hf
  | .arrayNewElem _ _, hf => by simp [Frag.instr] at hf
  | .arrayGet _ _, hf => by simp [Frag.instr] at hf
  | .arraySet _, hf => by simp [Frag.instr] at hf
  | .arrayLen, hf => by simp [Frag.instr] at hf
  | .arrayFill _, hf => by simp [Frag.instr] at hf
  | .arrayCopy _ _, hf => by simp [Frag.instr] at hf
  | .arrayInitData _ _, hf => by simp [Frag.instr] at hf
  | .arrayInitElem _ _, hf => by simp [Frag.instr] at hf
  | .refI31, hf => by simp [Frag.instr] at hf
  | .i31Get _, hf => by simp [Frag.instr] at hf
  | .add128, hf => by simp [Frag.instr] at hf
  | .sub128, hf => by simp [Frag.instr] at hf
  | .mulWide _, hf => by simp [Frag.instr] at hf
  | .vecConst _, hf => by simp [Frag.instr] at hf
  | .vecUnOp _, hf => by simp [Frag.instr] at hf
  | .vecBinOp _, hf => by simp [Frag.instr] at hf
  | .vecTest _, hf => by simp [Frag.instr] at hf
  | .vecShift _, hf => by simp [Frag.instr] at hf
  | .vecBitmask _, hf => by simp [Frag.instr] at hf
  | .vecTernOp _, hf => by simp [Frag.instr] at hf
  | .vecBitselect, hf => by simp [Frag.instr] at hf
  | .vecLoad _ _ _, hf => by simp [Frag.instr] at hf
  | .vecStore _ _, hf => by simp [Frag.instr] at hf
  | .vecLoadLane _ _ _ _, hf => by simp [Frag.instr] at hf
  | .vecStoreLane _ _ _ _, hf => by simp [Frag.instr] at hf
  | .vecLoadSplat _ _ _, hf => by simp [Frag.instr] at hf
  | .vecExtract _ _ _, hf => by simp [Frag.instr] at hf
  | .vecReplace _ _, hf => by simp [Frag.instr] at hf
  | .vecSplat _, hf => by simp [Frag.instr] at hf
  | .vecShuffle _, hf => by simp [Frag.instr] at hf
  | .externConvertAny, hf => by simp [Frag.instr] at hf
  | .anyConvertExtern, hf => by simp [Frag.instr] at hf
  | .hinted _ _, hf => by simp [Frag.instr] at hf
  | .ifAnnotation _ _ _, hf => by simp [Frag.instr] at hf
  | .sugar _ _ _, hf => by simp [Frag.instr] at hf

theorem frag_preorderList : ∀ (l : List BInstr), Frag.list l = true →
    (Target.preorderList l).any (fun | .hinted .. => true | _ => false) = false
  | [], _ => rfl
  | i :: l, hf => by
    simp only [Frag.list, Bool.and_eq_true] at hf
    simp only [Target.preorderList, List.any_append, frag_preorder i hf.1,
      frag_preorderList l hf.2, Bool.false_or]

end

theorem frag_hintFree {l : List BInstr} (hf : Frag.list l = true) :
    Binary.hasHints l = false ∧ Target.attachHints [] l = .ok l := by
  refine ⟨frag_preorderList l hf, ?_⟩
  unfold Target.attachHints
  have := frag_attachList l hf 0
  rcases h : Target.attachList [] l 0 with ⟨b, k⟩
  rw [h] at this
  simp at this
  subst this
  simp

mutual

theorem frag_dataIdxs : ∀ (i : BInstr), Frag.instr i = true →
    ∀ {ci : Silmaril.Wasm.Instr}, Bridge.toCoreInstr i = .ok ci →
      Silmaril.Wasm.Binary.Core.Instr.dataIdxs ci = []
  | .block () bt body, hf, ci, h => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstr] at h
    obtain ⟨t, is, -, hb, rfl⟩ := bind_ok2 h
    have := frag_dataIdxsList body hf.2 hb
    simp only [Silmaril.Wasm.Binary.Core.Expr.dataIdxs, List.flatMap_eq_nil_iff] at this
    simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
    exact this
  | .loop () bt body, hf, ci, h => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstr] at h
    obtain ⟨t, is, -, hb, rfl⟩ := bind_ok2 h
    have := frag_dataIdxsList body hf.2 hb
    simp only [Silmaril.Wasm.Binary.Core.Expr.dataIdxs, List.flatMap_eq_nil_iff] at this
    simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
    exact this
  | .if () bt th el, hf, ci, h => by
    simp only [Frag.instr, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstr] at h
    obtain ⟨t, is₁, is₂, -, h1, h2, rfl⟩ := bind_ok3 h
    have a1 := frag_dataIdxsList th hf.1.2 h1
    have a2 := frag_dataIdxsList el hf.2 h2
    simp only [Silmaril.Wasm.Binary.Core.Expr.dataIdxs, List.flatMap_eq_nil_iff] at a1 a2
    simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
    exact ⟨a1, a2⟩
  | .unreachable, _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .nop, _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .br _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .brIf _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .brTable _ _, _, ci, h => by obtain ⟨y, z, -, -, rfl⟩ := bind_ok2 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .«return», _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .call _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .returnCall _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .drop, _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .select _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .localGet _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .localSet _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .localTee _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .globalGet _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .globalSet _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .load _ _ _, _, ci, h => by obtain ⟨y, z, -, -, rfl⟩ := bind_ok2 h; split <;> simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .loadS _ _ _ _ _, _, ci, h => by obtain ⟨y, z, w, -, -, -, rfl⟩ := bind_ok3 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .store _ _ _, _, ci, h => by obtain ⟨y, z, -, -, rfl⟩ := bind_ok2 h; split <;> simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .storeS _ _ _ _, _, ci, h => by obtain ⟨y, z, w, -, -, -, rfl⟩ := bind_ok3 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .memorySize _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .memoryGrow _, _, ci, h => by obtain ⟨y, -, rfl⟩ := bind_ok1 h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .const (.i32 _), _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .const (.i64 _), _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .const (.f32 _), _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .const (.f64 _), _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .binOp op, _, ci, h => by
    cases h
    rcases op with o | o | o | o <;> cases o <;>
      simp [Bridge.toCoreBinOp, Bridge.toCoreIntBin, Bridge.toCoreFloatBin, Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .unOp op, hf, ci, h => by
    clear hf
    simp only [Bridge.toCoreInstr] at h
    rcases op with o | o | o | o <;> cases o <;> (try (rename_i w; cases w)) <;>
      simp only [Bridge.toCoreUnOp, Bridge.toCoreIntUn, Bridge.toCoreFloatUn] at h <;>
      cases h <;> simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .i32WrapI64, _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .i64ExtendI32 _, _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .f32DemoteF64, _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .f64PromoteF32, _, ci, h => by cases h; simp [Silmaril.Wasm.Binary.Core.Instr.dataIdxs]
  | .tryTable _ _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .«try» _ _ _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .throw _, hf, _, _ => by simp [Frag.instr] at hf
  | .throwRef, hf, _, _ => by simp [Frag.instr] at hf
  | .contNew _, hf, _, _ => by simp [Frag.instr] at hf
  | .contBind _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .suspend _, hf, _, _ => by simp [Frag.instr] at hf
  | .resume _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .resumeThrow _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .resumeThrowRef _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .switch _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .brOnNull _, hf, _, _ => by simp [Frag.instr] at hf
  | .brOnNonNull _, hf, _, _ => by simp [Frag.instr] at hf
  | .brOnCast _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .brOnCastFail _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .brOnCastDescEq _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .brOnCastDescEqFail _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .callRef _, hf, _, _ => by simp [Frag.instr] at hf
  | .callIndirect _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .returnCallRef _, hf, _, _ => by simp [Frag.instr] at hf
  | .returnCallIndirect _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .atomic _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .atomicFence, hf, _, _ => by simp [Frag.instr] at hf
  | .memoryFill _, hf, _, _ => by simp [Frag.instr] at hf
  | .memoryCopy _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .memoryInit _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .dataDrop _, hf, _, _ => by simp [Frag.instr] at hf
  | .tableGet _, hf, _, _ => by simp [Frag.instr] at hf
  | .tableSet _, hf, _, _ => by simp [Frag.instr] at hf
  | .tableSize _, hf, _, _ => by simp [Frag.instr] at hf
  | .tableGrow _, hf, _, _ => by simp [Frag.instr] at hf
  | .tableFill _, hf, _, _ => by simp [Frag.instr] at hf
  | .tableCopy _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .tableInit _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .elemDrop _, hf, _, _ => by simp [Frag.instr] at hf
  | .refNull _, hf, _, _ => by simp [Frag.instr] at hf
  | .refFunc _, hf, _, _ => by simp [Frag.instr] at hf
  | .refIsNull, hf, _, _ => by simp [Frag.instr] at hf
  | .refAsNonNull, hf, _, _ => by simp [Frag.instr] at hf
  | .refEq, hf, _, _ => by simp [Frag.instr] at hf
  | .refTest _, hf, _, _ => by simp [Frag.instr] at hf
  | .refCast _, hf, _, _ => by simp [Frag.instr] at hf
  | .refCastDescEq _, hf, _, _ => by simp [Frag.instr] at hf
  | .refGetDesc _, hf, _, _ => by simp [Frag.instr] at hf
  | .structNew _, hf, _, _ => by simp [Frag.instr] at hf
  | .structNewDefault _, hf, _, _ => by simp [Frag.instr] at hf
  | .structNewDesc _, hf, _, _ => by simp [Frag.instr] at hf
  | .structNewDefaultDesc _, hf, _, _ => by simp [Frag.instr] at hf
  | .structGet _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .structSet _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .arrayNew _, hf, _, _ => by simp [Frag.instr] at hf
  | .arrayNewDefault _, hf, _, _ => by simp [Frag.instr] at hf
  | .arrayNewFixed _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .arrayNewData _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .arrayNewElem _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .arrayGet _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .arraySet _, hf, _, _ => by simp [Frag.instr] at hf
  | .arrayLen, hf, _, _ => by simp [Frag.instr] at hf
  | .arrayFill _, hf, _, _ => by simp [Frag.instr] at hf
  | .arrayCopy _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .arrayInitData _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .arrayInitElem _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .refI31, hf, _, _ => by simp [Frag.instr] at hf
  | .i31Get _, hf, _, _ => by simp [Frag.instr] at hf
  | .add128, hf, _, _ => by simp [Frag.instr] at hf
  | .sub128, hf, _, _ => by simp [Frag.instr] at hf
  | .mulWide _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecConst _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecUnOp _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecBinOp _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecTest _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecShift _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecBitmask _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecTernOp _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecBitselect, hf, _, _ => by simp [Frag.instr] at hf
  | .vecLoad _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecStore _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecLoadLane _ _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecStoreLane _ _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecLoadSplat _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecExtract _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecReplace _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecSplat _, hf, _, _ => by simp [Frag.instr] at hf
  | .vecShuffle _, hf, _, _ => by simp [Frag.instr] at hf
  | .externConvertAny, hf, _, _ => by simp [Frag.instr] at hf
  | .anyConvertExtern, hf, _, _ => by simp [Frag.instr] at hf
  | .hinted _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .ifAnnotation _ _ _, hf, _, _ => by simp [Frag.instr] at hf
  | .sugar _ _ _, hf, _, _ => by simp [Frag.instr] at hf

theorem frag_dataIdxsList : ∀ (l : List BInstr), Frag.list l = true →
    ∀ {is : List Silmaril.Wasm.Instr}, Bridge.toCoreInstrs l = .ok is →
      Silmaril.Wasm.Binary.Core.Expr.dataIdxs is = []
  | [], _, is, h => by cases h; rfl
  | i :: l, hf, is, h => by
    simp only [Frag.list, Bool.and_eq_true] at hf
    simp only [Bridge.toCoreInstrs] at h
    obtain ⟨ci, cs, hi, hl, rfl⟩ := bind_ok2 h
    have := frag_dataIdxsList l hf.2 hl
    simp only [Silmaril.Wasm.Binary.Core.Expr.dataIdxs] at this ⊢
    simp [frag_dataIdxs i hf.1 hi, this]

end

theorem frame_bodies {F : Silmaril.Wasm.Binary.Core.Forms} : ∀ {codes : List Target.Code},
    (∀ c ∈ codes, Frag.list c.body = true ∧ ∃ e, Bridge.toCoreInstrs c.body = .ok e) →
      ∃ bbs, List.Forall₂ (fun c bb => Emits (Binary.expr c.body) bb) codes bbs ∧
        List.Forall₂ (fun c bb => ∀ e, Bridge.toCoreInstrs c.body = .ok e →
          Silmaril.Wasm.Binary.Core.Expr F bb e) codes bbs
  | [], _ => ⟨[], .nil, .nil⟩
  | c :: cs, h => by
    obtain ⟨hf, e0, he0⟩ := h c (by simp)
    obtain ⟨b, heb, hgb⟩ := expr_core (F := F) hf he0
    obtain ⟨bbs, h1, h2⟩ := frame_bodies (codes := cs) (fun c' hc' => h c' (by simp [hc']))
    refine ⟨b :: bbs, .cons heb h1, .cons (fun e he => ?_) h2⟩
    rw [he0] at he
    cases he
    exact hgb

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar
