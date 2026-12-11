module

public import Veir.Data.LLVM.Int.Basic
public import Silmaril.Machine.Ghidra.Varint.Codec.Memory
import all Veir.Data.LLVM.Int.Basic
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Memory guards for the SQLite codec. These expressions use VeIR's typed
semantics for unflagged arithmetic, unsigned comparison (predicate 7) and
selection. The proofs cover the integer operations. The choice and wiring
of instructions in the emitted artifact remain outside these proofs. -/

@[expose] public section

namespace GhidraReplay.Codec.Span

open Veir.Data
open Silmaril.Machine.Ghidra.Varint.Codec

/-- Encode a nonnegative argument or constant at the given width. -/
def word (w x : Nat) : LLVM.Int w := .val (BitVec.ofNat w x)

def bit (b : Bool) : LLVM.Int 1 := .val (BitVec.ofBool b)

def widen (x : Nat) : LLVM.Int 65 :=
  (word 64 x).zext 65 false (by decide)

/-- The first component is inclusive and the second exclusive. -/
abbrev Ends := LLVM.Int 65 × LLVM.Int 65

def span (base : Nat) (length : LLVM.Int 65) : Ends :=
  let lo := widen base
  (lo, lo.add length)

def inside (region access : Ends) : LLVM.Int 1 :=
  (region.1.icmp access.1 .ule).and (access.2.icmp region.2 .ule)

def separate (a b : Ends) : LLVM.Int 1 :=
  (a.2.icmp b.1 .ule).or (b.2.icmp a.1 .ule)

/-- The entry guard reserves caller linkage along with scratch space. -/
def layout (l : Layout) : LLVM.Int 1 :=
  let buf := span l.buffer (word 65 9)
  let out := span l.result (word 65 8)
  let (top, stop) := span l.rsp (word 65 8)
  let ten := word 65 10
  let reserved := (top.sub ten, stop)
  let limit := word 65 (2^64)
  let ok := ten.icmp top .ule
  let ok := ok.and (buf.2.icmp limit .ule)
  let ok := ok.and (out.2.icmp limit .ule)
  let ok := ok.and (stop.icmp limit .ule)
  let ok := ok.and (separate buf out)
  let ok := ok.and (separate buf reserved)
  ok.and (separate out reserved)

/-- Bounds guard and tag selection, in the order used by the memory access. -/
def check (l : Layout) (base length addr size : Nat) : LLVM.Int 1 × LLVM.Int 64 :=
  let access := span addr (word 65 size)
  let backed := inside (span base (widen length)) access
  let buf := inside (span l.buffer (word 65 9)) access
  let out := inside (span l.result (word 65 8)) access
  let top := widen l.rsp
  let scratch := inside (top.sub (word 65 10), top) access
  let ok := backed.and (buf.or (out.or scratch))
  let tag := buf.select (word 64 0) (out.select (word 64 1) (word 64 2))
  (ok, tag)

def tagCode : Tag → Nat
  | .buffer => 0
  | .result => 1
  | .scratch => 2

private theorem widen_eq {n : Nat} (hn : n < 2^64) : widen n = word 65 n := by
  simp [widen, word, LLVM.Int.zext, Id.run, BitVec.setWidth_ofNat_of_le_of_lt (by decide : 64 ≤ 65) hn]

private theorem span_eq {b n : Nat} (hb : b < 2^64) :
    span b (word 65 n) = (word 65 b, word 65 (b + n)) := by
  rw [span, widen_eq hb]
  simp [word, LLVM.Int.add, Id.run, BitVec.ofNat_add]

private theorem sub_eq {n : Nat} (hn : 10 ≤ n) :
    (word 65 n).sub (word 65 10) = word 65 (n - 10) := by
  simp [word, LLVM.Int.sub, Id.run, BitVec.ofNat_sub_ofNat_of_le n 10 (by decide : 10 < 2^65) hn]

private theorem ule_eq {x y : Nat} (hx : x < 2^65) (hy : y < 2^65) :
    (word 65 x).icmp (word 65 y) .ule = bit (x ≤ y) := by
  simp [word, bit, LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, BitVec.ule_eq_decide,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem and_eq (p q : Bool) : (bit p).and (bit q) = bit (p && q) := by
  simp [bit, LLVM.Int.and, Id.run]

private theorem or_eq (p q : Bool) : (bit p).or (bit q) = bit (p || q) := by
  simp [bit, LLVM.Int.or, Id.run]

private theorem select_eq (p : Bool) (x y : LLVM.Int 64) :
    (bit p).select x y = if p then x else y := by
  cases p <;> rfl

/-- The exclusive endpoint retains its exact value even when it crosses 2^64. -/
theorem end_eq (origin length : Nat) (ho : origin < 2^64) (hl : length < 2^64) :
    (span origin (word 65 length)).2.toNat? = some (origin + length) := by
  rw [span_eq ho]
  simp [word, LLVM.Int.toNat?, Nat.mod_eq_of_lt (show origin + length < 2^65 by omega)]

/-- Both unsigned comparisons and the conjunction produce a concrete bit. -/
theorem inside_eq (origin length addr size : Nat)
    (ho : origin < 2^64) (hl : length < 2^64) (ha : addr < 2^64) (hs : size < 2^64) :
    inside (span origin (word 65 length)) (span addr (word 65 size)) =
      bit (origin ≤ addr && addr + size ≤ origin + length) := by
  rw [span_eq ho, span_eq ha]
  simp only [inside]
  rw [ule_eq (by omega) (by omega), ule_eq (by omega) (by omega), and_eq]

private theorem scratch_eq {l : Layout} {addr size : Nat} (hlo : 10 ≤ l.rsp)
    (hhi : l.rsp < 2^64) (ha : addr < 2^64) (hs : size < 2^64) :
    inside ((widen l.rsp).sub (word 65 10), widen l.rsp) (span addr (word 65 size)) =
      bit (l.scratch ≤ addr && addr + size ≤ l.rsp) := by
  rw [span_eq ha, widen_eq hhi, sub_eq hlo]
  simp only [inside, Layout.scratch]
  rw [ule_eq (by omega) (by omega), ule_eq (by omega) (by omega), and_eq]
  rfl

/-- For a valid layout and representable arguments, the typed arithmetic
tests the whole backed access and selects exactly the tag from `region`. -/
theorem check_eq_region (l : Layout) (s : State) (kind : Kind) (addr size : Nat)
    (valid : l.valid) (hb : s.base < 2^64) (hl : s.bytes.size < 2^64)
    (ha : addr < 2^64) (hs : size < 2^64) :
    let result := check l s.base s.bytes.size addr size
    match region l s kind addr size with
    | .ok tag => result = (bit true, word 64 (tagCode tag))
    | .error fault => result.1 = bit false ∧ fault = .bounds kind addr size := by
  simp only [Layout.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  simp only [check, widen_eq hl, inside_eq _ _ _ _ hb hl ha hs,
    inside_eq l.buffer 9 addr size (by omega) (by decide) ha hs,
    inside_eq l.result 8 addr size (by omega) (by decide) ha hs,
    scratch_eq (l := l) (by omega) (by omega) ha hs, and_eq, or_eq, select_eq, region]
  generalize (s.base ≤ addr && addr + size ≤ s.base + s.bytes.size) = backed
  generalize (l.buffer ≤ addr && addr + size ≤ l.buffer + 9) = buf
  generalize (l.result ≤ addr && addr + size ≤ l.result + 8) = out
  generalize (l.scratch ≤ addr && addr + size ≤ l.rsp) = scratch
  cases backed <;> cases buf <;> cases out <;> cases scratch <;> first | rfl | exact ⟨rfl, rfl⟩

/-- If RSP is below ten, the unflagged subtraction wraps but remains
concrete. The guard then rejects the layout. -/
theorem layout_eq (l : Layout) (hb : l.buffer < 2^64) (hr : l.result < 2^64)
    (hs : l.rsp < 2^64) : layout l = bit l.valid := by
  simp only [layout, span_eq hb, span_eq hr, span_eq hs, separate]
  by_cases h : 10 ≤ l.rsp
  · have stop : (l.rsp - 10) + 18 = l.rsp + 8 := by omega
    simp (disch := omega) only [sub_eq h, ule_eq, and_eq, or_eq, Layout.valid, disjoint,
      Layout.scratch, stop, h, decide_true, Bool.true_and, Bool.and_true]
    rfl
  · have wraps : (word 65 l.rsp).sub (word 65 10) = word 65 (2^65 - 10 + l.rsp) := by
      simp [word, LLVM.Int.sub, Id.run, BitVec.ofNat_sub_ofNat]
    simp (disch := omega) only [wraps, ule_eq, and_eq, or_eq, Layout.valid,
      h, decide_false, Bool.false_and, Bool.and_false]

run_cmd do
  for name in [``end_eq, ``inside_eq, ``layout_eq, ``check_eq_region] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {used}"

end GhidraReplay.Codec.Span
