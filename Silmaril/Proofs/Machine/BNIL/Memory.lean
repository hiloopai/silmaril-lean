module

public import Silmaril.Machine.BNIL.VeIRMemory
public import Silmaril.Proofs.Machine.BNIL.Bytes

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIR.Plan VeIRCore VeIRSound

variable {layout : MemoryLayout} {mem : Memory} {h : Heap}
  {byteBase width : Nat} {addr : Word} {address : UInt64}

private theorem fits_iff (r : MemRegion) (address : UInt64)
    (bound : r.base.toNat + r.size ≤ 2^64) (pos : 0 < width) (ok : width ≤ r.size) :
    evalPred .ule w64 (address - r.base) (r.size - width).toUInt64 =
      r.contains address width := by
  simp only [evalPred, MemRegion.contains, UInt64.le_iff_toNat_le,
    toNat_word (show r.size - width < 2^64 by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases lo : r.base.toNat ≤ address.toNat
  · omega
  · rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by have := UInt64.toNat_lt r.base; omega)]
    omega

private theorem eval_regionFits (r : MemRegion) (bound : r.base.toNat + r.size ≤ 2^64)
    (pos : 0 < width) (haddr : addr.eval h = .ok address) :
    (regionFits r width addr).eval h = .ok (truth (r.contains address width)) := by
  unfold regionFits
  split
  · rename_i ok
    rw [← fits_iff r address bound pos ok, Scalar.eval, Scalar.eval, haddr, eval_num,
      Scalar.eval]
    simp [evalBin, BinOp.isShift, w64, mask64_eq, bind, Except.bind, pure, Except.pure]
  · have no : r.contains address width = false := by
      simp only [MemRegion.contains, Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    rw [no]
    rfl

private theorem eval_orTruth (a b : Bool) :
    evalBin .or w1 (truth a) (truth b) = .ok (truth (a || b)) := by
  cases a <;> cases b <;> rfl

private theorem eval_anyRegion (rs : List MemRegion)
    (bound : ∀ r ∈ rs, r.base.toNat + r.size ≤ 2^64) (pos : 0 < width)
    (haddr : addr.eval h = .ok address) :
    (anyRegion width addr rs).eval h = .ok (truth (rs.any (·.contains address width))) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have first := eval_regionFits r (bound r List.mem_cons_self) pos haddr
    rw [anyRegion, List.any_cons]
    split
    · rename_i last
      simp only [List.isEmpty_iff] at last
      subst rs
      simpa using first
    · rw [Scalar.eval, first, ih (fun s hs => bound s (List.mem_cons_of_mem _ hs))]
      exact eval_orTruth _ _

theorem eval_inBounds (valid : layout.valid = true) (pos : 0 < width)
    (haddr : addr.eval h = .ok address) :
    (inBounds layout width addr).eval h = .ok (truth (layout.contains address width)) :=
  eval_anyRegion layout.regions (fun _ hr => regions_bounded valid hr) pos haddr

private theorem add_bias (address base : UInt64) (n : Nat) :
    address + (n.toUInt64 - base) = (n + (address - base).toNat).toUInt64 := by
  change address + (UInt64.ofNat n - base) = UInt64.ofNat (n + (address - base).toNat)
  rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg,
    ← UInt64.add_assoc, ← UInt64.add_assoc, UInt64.add_comm address]

/-- Even the unselected branches of a select have defined arithmetic. The
    address equation applies when the search actually finds a region. -/
private theorem eval_byteBias (rs : List MemRegion) (extra before : Nat)
    (bound : ∀ r ∈ rs, r.base.toNat + r.size ≤ 2^64) (pos : 0 < width)
    (haddr : addr.eval h = .ok address) :
    ∃ bias, (byteBias width addr (extra + before) rs).eval h = .ok bias ∧
      ∀ idx, flatIndexAt rs address width before = some idx →
        address + bias = (extra + idx).toUInt64 := by
  induction rs generalizing before with
  | nil => exact ⟨0, rfl, fun _ he => by contradiction⟩
  | cons r rs ih =>
    have first := eval_regionFits r (bound r List.mem_cons_self) pos haddr
    have literal (v : UInt64) : (Scalar.lit w64 v).eval h = .ok v := by
      simp [Scalar.eval, w64, mask64_eq, pure, Except.pure]
    have hit : address + ((extra + before).toUInt64 - r.base) =
        (extra + (before + (address - r.base).toNat)).toUInt64 := by
      rw [add_bias, Nat.add_assoc]
    rw [byteBias]
    dsimp only
    split
    · rename_i last
      rw [List.isEmpty_iff] at last
      subst rs
      refine ⟨_, literal _, ?_⟩
      intro idx found
      rw [flatIndexAt] at found
      split at found
      · cases found
        exact hit
      · contradiction
    · obtain ⟨bias, eval, fits⟩ := ih (before + r.size)
        (fun s hs => bound s (List.mem_cons_of_mem _ hs))
      rw [Scalar.eval, first, literal, Nat.add_assoc, eval]
      cases hr : r.contains address width with
      | false =>
        refine ⟨bias, by rfl, ?_⟩
        simpa only [flatIndexAt, hr, Bool.false_eq_true, ite_false] using fits
      | true =>
        refine ⟨(extra + before).toUInt64 - r.base, by rfl, ?_⟩
        intro idx found
        rw [flatIndexAt, ite_eq_left hr] at found
        cases found
        exact hit

theorem eval_byteAddr (valid : layout.valid = true) (pos : 0 < width)
    (haddr : addr.eval h = .ok address) {idx : Nat}
    (found : flatIndex layout address width = some idx) (i : Nat) :
    (byteAddr layout byteBase width addr i).eval h = .ok (byteBase + (idx + i)).toUInt64 := by
  obtain ⟨bias, heval, fits⟩ := eval_byteBias layout.regions (byteBase + i) 0
    (fun _ hr => regions_bounded valid hr) pos haddr
  rw [Nat.add_zero] at heval
  rw [byteAddr, Scalar.eval, haddr, heval]
  have same : byteBase + i + idx = byteBase + (idx + i) := by omega
  simp [evalBin, BinOp.isShift, w64, mask64_eq, bind, Except.bind, fits idx found, same]


private theorem some_flatIndex (inside : layout.contains address width = true) :
    ∃ idx, flatIndex layout address width = some idx :=
  Option.isSome_iff_exists.mp ((flatIndex_isSome _ _ _).trans inside)

private def Readable (h : Heap) (atByte : Nat → Word) (mem : Memory)
    (address : UInt64) (width : Nat) : Prop :=
  ∀ i < width, (Scalar.read (atByte i)).eval h =
    .ok (snapshotWord mem[address + i.toUInt64]?)

private theorem readable_bytes (valid : layout.valid = true) (pos : 0 < width)
    (bytes : BytesAt h byteBase layout mem) (h64 : byteBase + layout.totalSize < 2^64)
    (haddr : addr.eval h = .ok address) (inside : layout.contains address width = true) :
    Readable h (byteAddr layout byteBase width addr) mem address width := by
  obtain ⟨idx, found⟩ := some_flatIndex inside
  intro i hi
  have bound := flatIndex_bound found
  have fits : byteBase + (idx + i) < 2^64 := by omega
  rw [Scalar.eval, eval_byteAddr valid pos haddr found]
  simp only [bind, Except.bind, toNat_word fits, bytes _ _ (snapshot_getByte mem found hi)]
  rfl

private theorem not_sentinel (b : Option UInt8) :
    evalPred .ne w64 (snapshotWord b) (256 : Nat).toUInt64 = b.isSome := by
  cases b with
  | none => rw [snapshotWord]; rfl
  | some byte =>
    have ne : byte.toUInt64 ≠ 256 := by
      intro eq
      have hn := congrArg UInt64.toNat eq
      rw [UInt8.toNat_toUInt64] at hn
      change byte.toNat = 256 at hn
      have := UInt8.toNat_lt byte
      omega
    rw [snapshotWord]
    change (byte.toUInt64 != 256) = true
    simp [ne]

private theorem eval_andTruth (a b : Bool) :
    evalBin .and w1 (truth a) (truth b) = .ok (truth (a && b)) := by
  cases a <;> cases b <;> rfl

/-- All bytes may be checked eagerly. The correspondence only needs the
    success bit, independent of the partial word and the first failing byte. -/
private theorem eval_initLoop {atByte : Nat → Word} (endian : Endian)
    (read : Readable h atByte mem address width)
    (i n : Nat) (range : i + n ≤ width) :
    ∃ ok, (initLoop atByte i n).eval h = .ok (truth ok) ∧
      ∀ acc, (loadLoop mem address width endian i n acc).isOk = ok := by
  induction n generalizing i with
  | zero => exact ⟨true, rfl, fun _ => rfl⟩
  | succ n ih =>
    have head : (Scalar.cmp .ne (.read (atByte i)) (num 256)).eval h =
        .ok (truth mem[address + i.toUInt64]?.isSome) := by
      rw [Scalar.eval, read i (by omega), eval_num, ← not_sentinel]
      rfl
    obtain ⟨tail, right, eq⟩ := ih (i + 1) (by omega)
    refine ⟨mem[address + i.toUInt64]?.isSome && tail, ?_, ?_⟩
    · rw [initLoop]
      dsimp only
      split
      · subst n
        have ht : true = tail := eq 0
        rw [← ht, Bool.and_true]
        exact head
      · rw [Scalar.eval, head, right]
        exact eval_andTruth _ _
    · intro acc
      rw [loadLoop]
      cases mem[address + i.toUInt64]? with
      | none => rfl
      | some byte => exact eq _

theorem eval_initialized (endian : Endian) (valid : layout.valid = true) (pos : 0 < width)
    (bytes : BytesAt h byteBase layout mem) (h64 : byteBase + layout.totalSize < 2^64)
    (haddr : addr.eval h = .ok address) (inside : layout.contains address width = true) :
    (initialized layout byteBase width addr).eval h =
      .ok (truth (loadBytes mem address width endian).isOk) := by
  have read := readable_bytes valid pos bytes h64 haddr inside
  obtain ⟨_, heval, eq⟩ := eval_initLoop endian read 0 width (by omega)
  rw [loadBytes_eq_loop, eq]
  exact heval

private theorem eval_shiftByte {op : BinOp} (hop : op = .shl ∨ op = .lshr) (amount : Nat)
    {value : Word} {v : UInt64} (hv : value.eval h = .ok v) :
    (shiftByte op value amount).eval h = evalBin op w64 v amount.toUInt64 := by
  rw [shiftByte]
  split
  · subst amount
    rw [hv]
    rcases hop with rfl | rfl <;> simp [evalBin, BinOp.isShift, w64, mask64_eq]
  · rw [Scalar.eval, hv, eval_num]
    rfl

private theorem eval_assembleWord {atByte : Nat → Word} {endian : Endian}
    (read : Readable h atByte mem address width) (hw : width ≤ 8)
    {i n : Nat} (range : i + n ≤ width) {acc : Word} {a result : UInt64}
    (ha : acc.eval h = .ok a) (load : loadLoop mem address width endian i n a = .ok result) :
    (assembleWord atByte width endian i n acc).eval h = .ok result := by
  induction n generalizing i a acc with
  | zero =>
    rw [loadLoop] at load
    exact ha.trans load
  | succ n ih =>
    rw [loadLoop] at load
    have hi : i < width := by omega
    cases hb : mem[address + i.toUInt64]? with
    | none => rw [hb] at load; contradiction
    | some byte =>
      rw [hb] at load
      have hv := read i hi
      rw [hb, snapshotWord] at hv
      rw [assembleWord]
      refine ih (i := i + 1) (by omega) ?_ load
      rw [Scalar.eval, ha, eval_shiftByte (.inl rfl) _ hv]
      exact veir_load_byte endian width i byte a hw hi

theorem eval_loadWord {endian : Endian} {result : UInt64}
    (valid : layout.valid = true) (pos : 0 < width)
    (bytes : BytesAt h byteBase layout mem) (h64 : byteBase + layout.totalSize < 2^64)
    (hw : width ≤ 8) (haddr : addr.eval h = .ok address)
    (inside : layout.contains address width = true)
    (hload : loadBytes mem address width endian = .ok result) :
    (loadWord layout byteBase width endian addr).eval h = .ok result := by
  rw [loadBytes_eq_loop] at hload
  exact eval_assembleWord (readable_bytes valid pos bytes h64 haddr inside)
    hw (by omega) (eval_num h 0) hload

private theorem eval_extractByte (endian : Endian) {i : Nat} (hw : width ≤ 8) (hi : i < width)
    {value : Word} {v : UInt64} (hv : value.eval h = .ok v) :
    (Scalar.bin .and (shiftByte .lshr value (byteShift endian width i)) (num 255)).eval h =
      .ok (byteAt endian width i v).toUInt64 := by
  have shift := veir_store_byte endian width i v hw hi
  rw [Scalar.eval, eval_shiftByte (.inr rfl) _ hv, eval_num]
  cases hs : evalBin .lshr w64 v (byteShift endian width i).toUInt64 with
  | error msg => rw [hs] at shift; contradiction
  | ok word =>
    rw [hs] at shift
    have byte : word.toUInt8 = byteAt endian width i v := Except.ok.inj shift
    rw [← byte]
    change Except.ok (word &&& (255 : UInt64)) = Except.ok word.toUInt8.toUInt64
    apply congrArg Except.ok
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
    exact Nat.and_two_pow_sub_one_eq_mod word.toNat 8

theorem BytesAt.put {idx i : Nat} (bytes : BytesAt h byteBase layout mem)
    (valid : layout.valid = true) (found : flatIndex layout address width = some idx)
    (hi : i < width) (b : UInt8) :
    BytesAt (h.put (byteBase + (idx + i)) b.toUInt64) byteBase layout
      (mem.insert (address + i.toUInt64) b) := by
  intro j x hx
  have fits : idx + i < (expectedSnapshot layout mem).length := by
    have := flatIndex_bound found
    rw [expectedSnapshot_length]
    omega
  rw [snapshot_setByte mem b valid found hi, List.getElem?_set] at hx
  rw [Heap.put]
  by_cases eq : idx + i = j
  · rw [ite_eq_left eq, ite_eq_left fits] at hx
    cases hx
    rw [ite_eq_left (by omega : byteBase + j = byteBase + (idx + i)), snapshotWord]
  · rw [ite_eq_right eq] at hx
    rw [ite_eq_right (by omega : byteBase + j ≠ byteBase + (idx + i))]
    exact bytes _ _ hx

private theorem eval_scatter {out : Heap} {idx size : Nat} {value : Word} {v : UInt64}
    (endian : Endian) (valid : layout.valid = true) (pos : 0 < width)
    (bytes : BytesAt out byteBase layout mem) (fits : byteBase + layout.totalSize ≤ size)
    (h64 : size < 2^64) (hw : width ≤ 8)
    (haddr : addr.eval h = .ok address) (hv : value.eval h = .ok v)
    (found : flatIndex layout address width = some idx)
    (i n : Nat) (range : i + n ≤ width) :
    ∃ after, evalWrites size h out
        (scatter (byteAddr layout byteBase width addr) width endian value i n) = .ok after ∧
      BytesAt after byteBase layout (storeLoop mem address width endian v i n) ∧
      Unchanged out after byteBase (byteBase + layout.totalSize) := by
  induction n generalizing mem out i with
  | zero => exact ⟨out, rfl, bytes, fun _ _ => rfl⟩
  | succ n ih =>
    have hi : i < width := by omega
    have bound := flatIndex_bound found
    have small : byteBase + (idx + i) < size := by omega
    let b := byteAt endian width i v
    have same : Unchanged out (out.put (byteBase + (idx + i)) b.toUInt64)
        byteBase (byteBase + layout.totalSize) := by
      intro j hj
      exact ite_eq_right (by omega : j ≠ byteBase + (idx + i))
    obtain ⟨after, eval, good, stable⟩ :=
      ih (bytes.put valid found hi b) (i + 1) (by omega)
    refine ⟨after, ?_, good, same.trans stable⟩
    rw [scatter]
    dsimp only
    rw [evalWrites, eval_byteAddr valid pos haddr found, eval_extractByte endian hw hi hv]
    simp only [bind, Except.bind, toNat_word (Nat.lt_trans small h64), small, ite_true]
    exact eval

/-- Addresses and values in a jump are evaluated on the incoming heap, even
    when earlier writes have changed the output heap. Nothing outside the byte
    allocation is disturbed, including the trace and suspended activations. -/
theorem eval_storeWord {out : Heap} {size : Nat} {value : Word} {v : UInt64}
    (endian : Endian) (valid : layout.valid = true) (pos : 0 < width)
    (bytes : BytesAt out byteBase layout mem) (fits : byteBase + layout.totalSize ≤ size)
    (h64 : size < 2^64) (hw : width ≤ 8)
    (haddr : addr.eval h = .ok address) (hv : value.eval h = .ok v)
    (inside : layout.contains address width = true) :
    ∃ after, evalWrites size h out
        (storeWord layout byteBase width endian addr value) = .ok after ∧
      BytesAt after byteBase layout (storeBytes mem address width endian v) ∧
      Unchanged out after byteBase (byteBase + layout.totalSize) := by
  obtain ⟨idx, found⟩ := some_flatIndex inside
  rw [storeBytes_eq_loop]
  exact eval_scatter endian valid pos bytes fits h64 hw haddr hv found 0 width (by omega)

end Silmaril.Proofs.Machine.BNIL.Simulation
