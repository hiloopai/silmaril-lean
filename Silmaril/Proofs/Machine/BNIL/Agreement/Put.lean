module

public import Silmaril.Machine.BNIL.Agreement.Fixtures
public import Silmaril.Machine.BNIL.Agreement.PutDefs
import Silmaril.Proofs.Machine.BNIL.Source

/-! The dispatchers have equal observations up to the tail transfer.
For the direct returns we synchronize at the actual stores. Between stores
the kernel reduces only scalar assignments. The access checks remain under
bind, so the same equations account for failing layouts and addresses. -/

public section

namespace Silmaril.Machine.BNIL.Agreement.Proofs

open Silmaril.Proofs.Machine.BNIL.Simulation

private theorem mask64 (x : UInt64) : mask 64 x = x := UInt64.and_neg_one

private def branch (b : Bool) (yes no : Nat) := if truth b != 0 then yes else no

private def atBlock (fn : Function) (addr x frame : UInt64) (prev pc : Nat) : Frame :=
  ⟨fn, pc, some prev, 0, ((Array.replicate fn.locals none).set! 0 (some addr)
     |>.set! 1 (some x) |>.set! 2 (some frame))⟩

private theorem invalid (p : Program) (layout : MemoryLayout) (tag addr x frame : UInt64)
    (initial : State) (fuel : Nat) (h : layout.valid ≠ true) :
    run p layout tag 0 [addr, x, frame] initial fuel = putShort layout tag addr x initial := by
  simp only [run, putShort, h]
  rfl

private theorem store (p : Program) (l : MemoryLayout) (tag : UInt64)
    (k : Nat) (f : Frame) (s : State) (addr value : UInt64)
    (h : sourceStep p l tag f [] s = (do
      checkAccess l addr 1
      return .next {f with index := f.index + 1} [] (writeByte tag addr value s))) :
    sourceRun p l tag (k + 1) f [] s = (do
      checkAccess l addr 1
      sourceRun p l tag k {f with index := f.index + 1} [] (writeByte tag addr value s)) := by
  rw [sourceRun, h, bind_assoc]
  rfl

private theorem mask8 (x : UInt64) : mask 8 (mask 8 x) = mask 8 x := by
  simp [mask, UInt64.and_assoc, UInt64.and_self]

private inductive Lift where
  | ll | ml | hl

private def Lift.fn : Lift → Function
  | .ll => putLL
  | .ml => putML
  | .hl => putHL

private def Lift.middle : Lift → Nat
  | .hl => 3
  | _ => 4

private def Lift.tail : Lift → Nat
  | .hl => 4
  | _ => 13

private def Lift.secondBranch (x : UInt64) : Lift → Nat
  | .hl => branch (decide (x > 16383)) 4 5
  | _ => branch (decide (x ≤ 16383)) 5 13

private theorem second_short (t : Lift) (x : UInt64) (h : x ≤ 16383) :
    t.secondBranch x = 5 := by
  cases t <;> simp only [Lift.secondBranch, decide_eq_true h,
      decide_eq_false (UInt64.not_lt.mpr h)] <;> rfl

private theorem second_long (t : Lift) (x : UInt64) (h : x > 16383) :
    t.secondBranch x = t.tail := by
  cases t <;> simp only [Lift.secondBranch, decide_eq_true h,
      decide_eq_false (UInt64.not_le.mpr h)] <;> rfl

private theorem first (t : Lift) (p : Program) (l : MemoryLayout) (tag addr x sp : UInt64)
    (s : State) (k : Nat) (hp : p.functions[0]? = some t.fn) (hl : l.valid = true) :
    run p l tag 0 [addr, x, sp] s (k + 1) =
      sourceRun p l tag k (atBlock t.fn addr x sp 0
        (branch (decide (mask 64 x ≤ 127)) 1 t.middle)) [] s := by
  rw [run_eq _ _ _ _ _ _ _ hl]
  simp only [entry, hp]
  cases t <;> rfl

private theorem second (t : Lift) (p : Program) (l : MemoryLayout) (tag addr x sp : UInt64)
    (s : State) (k : Nat) :
    sourceRun p l tag (k + 1) (atBlock t.fn addr x sp 0 t.middle) [] s =
      sourceRun p l tag k (atBlock t.fn addr x sp t.middle (t.secondBranch (mask 64 x))) [] s := by
  cases t <;> rfl

/-- Low bits, shifted word and high byte before the stores' own
    truncations. LLIL zero-extends writes to the backing register. -/
private def low (x : UInt64) : Lift → UInt64
  | .ll => mask 64 (mask 32 (mask 32 x &&& 127))
  | _ => mask 8 x &&& 127

private def shifted (x : UInt64) : Lift → UInt64
  | .ll =>
    let copy := mask 64 (mask 64 (mask 64 x))
    mask 64 (mask 64 (mask 64 copy >>> 7))
  | .ml => mask 8 (mask 64 (mask 64 x) >>> 7)
  | .hl => mask 8 (mask 64 x >>> 7)

private def high (x : UInt64) : Lift → UInt64
  | .ll => mask 64 (mask 32 (mask 32 (shifted x .ll) ||| 0xffffff80))
  | .ml => mask 8 (shifted x .ml) ||| 128
  | .hl => shifted x .hl ||| 128

/-- Live slots at the first store in block 5. HLIL has no preparatory
    instructions there. MLIL names three temporaries, LLIL reuses rax. -/
private def lowFrame (t : Lift) (addr x sp : UInt64) : Frame :=
  let f := atBlock t.fn addr x sp t.middle 5
  let lo := some (low x t)
  let hi := some (shifted x t)
  match t with
  | .hl => f
  | .ll => {f with index := 3, vars := #[some addr, lo, some sp, hi]}
  | .ml => {f with index := 3, vars := #[some addr, some x, some sp, none,
        some (mask 64 x), lo, hi, none, none]}

private def highFrame (t : Lift) (addr x sp : UInt64) : Frame :=
  let f := lowFrame t addr x sp
  let hi := some (high x t)
  match t with
  | .hl => {f with index := 1}
  | .ll => {f with index := 5, vars := f.vars.set! 3 hi}
  | .ml => {f with index := 5, vars := f.vars.set! 7 hi}

/-- LLIL and MLIL read the byte from a local. HLIL stores the expression. -/
private def payload (v : UInt64) : Lift → UInt64
  | .hl => v
  | _ => mask 8 v

private theorem low_eq (t : Lift) (x : UInt64) :
    mask 8 (payload (low x t) t) = mask 8 (x &&& 127) := by
  cases t <;> simp only [payload, low, mask, UInt64.and_assoc] <;> rfl

private theorem high_eq (t : Lift) (x : UInt64) :
    mask 8 (payload (high x t) t) = mask 8 ((x >>> 7) ||| 128) := by
  cases t <;> simp only [payload, high, shifted, mask64, mask8] <;> apply UInt64.toBitVec_inj.mp <;>
    simp only [mask, UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.and_or_distrib_right,
      BitVec.and_assoc] <;> rfl

private theorem two (t : Lift) (p : Program) (l : MemoryLayout) (tag addr x sp : UInt64)
    (s : State) (k : Nat) :
    sourceRun p l tag (k + 8) (atBlock t.fn addr x sp t.middle 5) [] s = (do
      checkAccess l (addr + 1) 1
      let after := writeByte tag (addr + 1) (x &&& 127) s
      checkAccess l addr 1
      return (2, writeByte tag addr ((x >>> 7) ||| 128) after)) := by
  let a := lowFrame t addr x sp
  let b := highFrame t addr x sp
  -- Extra ticks left after each store relative to the common ten-step bound.
  let i := match t with | .hl => 7 | _ => 4
  let j := match t with | .hl => 6 | _ => 2
  have start : sourceRun p l tag (k + 8) (atBlock t.fn addr x sp t.middle 5) [] s =
      sourceRun p l tag (k + i + 1) a [] s := by cases t <;> rfl
  have mid (s' : State) : sourceRun p l tag (k + i) {a with index := a.index + 1} [] s' =
      sourceRun p l tag (k + j + 1) b [] s' := by cases t <;> rfl
  rw [start, store _ _ _ _ _ _ (mask 64 (mask 64 addr + 1)) (payload (low x t) t)
    (by cases t <;> rfl), mask64, mask64]
  congr 1
  funext _
  rw [mid, store _ _ _ _ _ _ (mask 64 addr) (payload (high x t) t) (by cases t <;> rfl), mask64]
  unfold writeByte
  rw [low_eq, high_eq]
  cases t <;> rfl

private theorem short (t : Lift) (p : Program) (l : MemoryLayout) (tag addr x sp : UInt64)
    (s : State) (fuel : Nat) (hf : 10 ≤ fuel) (hp : p.functions[0]? = some t.fn)
    (hx : x ≤ 16383) :
    run p l tag 0 [addr, x, sp] s fuel = putShort l tag addr x s := by
  by_cases h : l.valid = true
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
    rw [first _ _ _ _ _ _ _ _ (k + 9) hp h, mask64]
    simp only [putShort, h, ↓reduceIte]
    by_cases h₁ : x ≤ 127
    · rw [ite_eq_left h₁, decide_eq_true h₁]
      change sourceRun p l tag (k + 9) (atBlock t.fn addr x sp 0 1) [] s = _
      rw [store _ _ _ _ _ _ (mask 64 addr) (mask 8 x) (by cases t <;> rfl), mask64]
      unfold writeByte
      rw [mask8]
      cases t <;> rfl
    · rw [ite_eq_right h₁, decide_eq_false h₁]
      change sourceRun p l tag (k + 9) (atBlock t.fn addr x sp 0 t.middle) [] s = _
      rw [second, mask64, second_short _ _ hx, two]
  · exact invalid _ _ _ _ _ _ _ _ h

private theorem long (t : Lift) (p : Program) (l : MemoryLayout) (tag addr x sp : UInt64)
    (s : State) (k : Nat) (hp : p.functions[0]? = some t.fn) (hx : 16383 < x) :
    run p l tag 0 [addr, x, sp] s (k + 3) = run p l tag 1 [addr, x, sp] s k := by
  by_cases h : l.valid = true
  · have h₁ : ¬x ≤ 127 := UInt64.not_le.mpr (UInt64.lt_of_le_of_lt (by decide) hx)
    rw [first _ _ _ _ _ _ _ _ (k + 2) hp h, mask64, decide_eq_false h₁, run_eq _ _ _ _ _ _ _ h]
    change sourceRun p l tag (k + 2) (atBlock t.fn addr x sp 0 t.middle) [] s = _
    rw [second, mask64, second_long _ _ hx, sourceRun]
    have jump : sourceStep p l tag (atBlock t.fn addr x sp t.middle t.tail) [] s =
        (do
          let g ← entry p 1 [mask 64 addr, mask 64 x, mask 64 sp]
          return SourceStep.next g [] s) := by cases t <;> rfl
    rw [jump, mask64, mask64, mask64, bind_assoc]
    rfl
  · simp only [run, h]
    rfl

theorem putLL_eq (p : Program) (layout : MemoryLayout) (tag addr x frame : UInt64)
    (initial : State) (fuel : Nat) (hf : 10 ≤ fuel) (hp : p.functions[0]? = some putLL)
    (hx : x ≤ 16383) :
    run p layout tag 0 [addr, x, frame] initial fuel = putShort layout tag addr x initial :=
  short .ll p layout tag addr x frame initial fuel hf hp hx

theorem putLL_tail (p : Program) (layout : MemoryLayout) (tag addr x frame : UInt64)
    (initial : State) (k : Nat) (hp : p.functions[0]? = some putLL) (hx : 16383 < x) :
    run p layout tag 0 [addr, x, frame] initial (k + 3) =
      run p layout tag 1 [addr, x, frame] initial k :=
  long .ll p layout tag addr x frame initial k hp hx

theorem putML_eq (p : Program) (layout : MemoryLayout) (tag addr x frame : UInt64)
    (initial : State) (fuel : Nat) (hf : 10 ≤ fuel) (hp : p.functions[0]? = some putML)
    (hx : x ≤ 16383) :
    run p layout tag 0 [addr, x, frame] initial fuel = putShort layout tag addr x initial :=
  short .ml p layout tag addr x frame initial fuel hf hp hx

theorem putML_tail (p : Program) (layout : MemoryLayout) (tag addr x frame : UInt64)
    (initial : State) (k : Nat) (hp : p.functions[0]? = some putML) (hx : 16383 < x) :
    run p layout tag 0 [addr, x, frame] initial (k + 3) =
      run p layout tag 1 [addr, x, frame] initial k :=
  long .ml p layout tag addr x frame initial k hp hx

theorem putHL_eq (p : Program) (layout : MemoryLayout) (tag addr x frame : UInt64)
    (initial : State) (fuel : Nat) (hf : 10 ≤ fuel) (hp : p.functions[0]? = some putHL)
    (hx : x ≤ 16383) :
    run p layout tag 0 [addr, x, frame] initial fuel = putShort layout tag addr x initial :=
  short .hl p layout tag addr x frame initial fuel hf hp hx

theorem putHL_tail (p : Program) (layout : MemoryLayout) (tag addr x frame : UInt64)
    (initial : State) (k : Nat) (hp : p.functions[0]? = some putHL) (hx : 16383 < x) :
    run p layout tag 0 [addr, x, frame] initial (k + 3) =
      run p layout tag 1 [addr, x, frame] initial k :=
  long .hl p layout tag addr x frame initial k hp hx

end Silmaril.Machine.BNIL.Agreement.Proofs
