module

public import Silmaril.Machine.BNIL.VeIRCode
public import Silmaril.Proofs.Machine.BNIL.Plan

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL (mask truth signExtend)
open Silmaril.Machine.BNIL.VeIRCore
open Silmaril.Machine.BNIL.VeIR.Plan

local instance : LawfulBEq Buffer where
  eq_of_beq := by
    intro a b
    cases a <;> cases b <;> simp [BEq.beq, instBEqBuffer.beq]
  rfl := by
    intro a
    cases a <;> simp [BEq.beq, instBEqBuffer.beq]

/-- A template can read precisely the initialized cells of the LLVM arena
    within its declared extent. The bound counts i64 elements. -/
structure Represents (s : State) (size : Nat) (h : Heap) : Prop where
  bound : size < 2^60
  base : s.pointer arenaRef = .ok ⟨.arena, 0⟩
  memory : ∃ cells : Std.HashMap Nat UInt64,
    s.memory[Buffer.arena]? = some ⟨.i64, size, cells⟩ ∧
    ∀ i, h i = if i < size then cells[i]? else none

/-- The reference is below the next fresh index for this block. -/
def Fresh (label : String) (n : Nat) (r : Ref) : Prop :=
  ∃ i, i < n ∧ r.name = tmp label i

/-- Register bindings below the supplied index survive the fragment. -/
def Keeps (label : String) (n : Nat) (s t : State) : Prop :=
  ∀ i, i < n → t.values[tmp label i]? = s.values[tmp label i]?

variable {label : String} {n m size : Nat} {s t u : State} {h : Heap}
  {r addr value : Ref} {w : Width} {v i : UInt64}

theorem Fresh.mono (hr : Fresh label n r) (le : n ≤ m) : Fresh label m r := by
  obtain ⟨i, hi, eq⟩ := hr
  exact ⟨i, Nat.lt_of_lt_of_le hi le, eq⟩

theorem Keeps.trans (keep : Keeps label n s t) (more : Keeps label m t u)
    (le : n ≤ m) : Keeps label n s u :=
  fun i hi => (more i (Nat.lt_of_lt_of_le hi le)).trans (keep i hi)

theorem Keeps.integer (keep : Keeps label n s t) (hr : Fresh label n r)
    (read : s.integer w r = .ok v) : t.integer w r = .ok v := by
  obtain ⟨i, hi, eq⟩ := hr
  simpa only [State.integer, State.lookup, eq, keep i hi] using read

private theorem mask64 (v : UInt64) : mask 64 v = v := by
  change v &&& (~~~(0 : UInt64)) = v
  bv_decide

theorem allocCode_sound (bound : size < 2^60) :
    ∃ t, (allocCode size).foldlM execInstruction {} = .ok t ∧
      Represents t size (fun _ => none) := by
  have eq : size.toUInt64.toNat = size := by
    change (UInt64.ofNat size).toNat = size
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp [allocCode, execInstruction, evalOp, bind, Except.bind, pure, Except.pure, State.integer,
    State.lookup, Value.ty, mask64, arenaRef, show w64.bits = 64 from rfl, eq]
  refine ⟨bound, ?_, ⟨{}, ?_, ?_⟩⟩
  · simp [State.pointer, State.lookup, arenaRef, Value.ty, bind, Except.bind, pure, Except.pure]
  · simp
  · simp

private def setReg (s : State) (label : String) (n : Nat) (x : Value) : State :=
  {s with values := s.values.insert (tmp label n) x}

private theorem tmp_ne_arena (label : String) (n : Nat) : tmp label n ≠ arenaRef.name := by
  intro eq
  have h := congrArg String.toList eq
  simp only [tmp, arenaRef, String.toList_append] at h
  change (['%', 'v'] ++ label.toList ++ ['_'] ++ n.repr.toList) = ['%', 'a', 'r', 'e', 'n', 'a'] at h
  simp at h

private theorem setReg_keeps (s : State) (label : String) (n : Nat) (x : Value) :
    Keeps label n s (setReg s label n x) := by
  intro i hi
  have ne : tmp label n ≠ tmp label i := fun eq =>
    (Nat.ne_of_gt hi) (Nat.repr_injective ((String.append_right_inj _).mp eq))
  simp [setReg, Std.HashMap.getElem?_insert, ne]

private theorem setReg_rep (hs : Represents s size h) (label : String) (n : Nat) (x : Value) :
    Represents (setReg s label n x) size h := by
  refine ⟨hs.bound, ?_, hs.memory⟩
  simpa only [State.pointer, State.lookup, setReg, Std.HashMap.getElem?_insert,
    beq_iff_eq, tmp_ne_arena, ite_false] using hs.base

private theorem setReg_exec (label : String) (n : Nat) {op : Op} {x : Value}
    (ev : evalOp s op = .ok (x, s)) :
    execInstruction s (.bind (tmp label n) op) = .ok (setReg s label n x) := by
  simp [execInstruction, ev, setReg, bind, Except.bind, pure, Except.pure]

private theorem setReg_integer (s : State) (label : String) (n : Nat) (w : Width) (v : UInt64) :
    (setReg s label n (.int w v)).integer w ⟨tmp label n, .int w⟩ = .ok v := by
  simp [setReg, State.integer, State.lookup, Value.ty, bind, Except.bind, pure, Except.pure]

private theorem setReg_pointer (s : State) (label : String) (n : Nat) (p : Pointer) :
    (setReg s label n (.ptr p)).pointer ⟨tmp label n, .ptr⟩ = .ok p := by
  simp [setReg, State.pointer, State.lookup, Value.ty, bind, Except.bind, pure, Except.pure]

private theorem gep_eval (hs : Represents s size h) (ha : s.integer w64 addr = .ok i)
    (hi : i.toNat < size) :
    evalOp s (.gepDyn .i64 arenaRef addr) = .ok (.ptr ⟨.arena, ↑i.toNat⟩, s) := by
  obtain ⟨cells, found, _⟩ := hs.memory
  have index : i.toInt64.toInt = ↑i.toNat := by
    change i.toInt64.toBitVec.toInt = _
    rw [UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_of_lt, UInt64.toNat_toBitVec]
    rw [UInt64.toNat_toBitVec]
    have := hs.bound
    omega
  simp [evalOp, hs.base, ha, allocation, found, index, bind, Except.bind, pure, Except.pure]

theorem storeCode_sound (label : String) (n : Nat) (hs : Represents s size h)
    (_fa : Fresh label n addr) (fv : Fresh label n value)
    (ha : s.integer w64 addr = .ok i) (hv : s.integer w64 value = .ok v)
    (hi : i.toNat < size) :
    ∃ t, (storeCode label n addr value).foldlM execInstruction s = .ok t ∧
      Represents t size (h.put i.toNat v) ∧ Keeps label n s t := by
  let p : Pointer := ⟨.arena, ↑i.toNat⟩
  let mid := setReg s label n (.ptr p)
  have first : execInstruction s (.bind (tmp label n) (.gepDyn .i64 arenaRef addr)) = .ok mid :=
    setReg_exec _ _ (gep_eval hs ha hi)
  have keep : Keeps label n s mid := setReg_keeps _ _ _ _
  have rep : Represents mid size h := setReg_rep hs _ _ _
  have val := keep.integer fv hv
  have ptr : mid.pointer ⟨tmp label n, .ptr⟩ = .ok p := setReg_pointer _ _ _ _
  obtain ⟨cells, found, agree⟩ := rep.memory
  have checked : checkedAccess mid p .i64 = .ok ⟨.i64, size, cells⟩ := by
    simp [checkedAccess, p, allocation, found, hi, bind, Except.bind, pure, Except.pure]
  let out := {mid with memory := mid.memory.insert .arena ⟨.i64, size, cells.insert i.toNat v⟩}
  refine ⟨out, ?_, ⟨rep.bound, rep.base, ⟨cells.insert i.toNat v, ?_, ?_⟩⟩, keep⟩
  · rw [storeCode, List.foldlM_cons, first]
    simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind]
    simp [execInstruction, Element.width, val, ptr, checked, bind, Except.bind, pure, Except.pure]
    simp [out, p]
  · simp [out]
  · intro j
    by_cases eq : j = i.toNat
    · subst j
      simp [Heap.put, hi]
    · simp [Heap.put, eq, agree, Std.HashMap.getElem?_insert, Ne.symm eq]

private theorem append_run {xs ys : List Instruction} (a : xs.foldlM execInstruction s = .ok t)
    (b : ys.foldlM execInstruction t = .ok u) :
    (xs ++ ys).foldlM execInstruction s = .ok u := by
  rw [List.foldlM_append, a]
  exact b

private theorem bindCode_sound {body : List Instruction} {op : Op}
    (run : body.foldlM execInstruction s = .ok t) (rep : Represents t size h)
    (le : n ≤ m) (keep : Keeps label n s t)
    (ty : op.resultType = .int w) (ev : evalOp t op = .ok (.int w v, t)) :
    let c := bindCode label m body op
    ∃ u, c.body.foldlM execInstruction s = .ok u ∧ Represents u size h ∧ n ≤ c.next ∧
      Keeps label n s u ∧ Fresh label c.next c.ref ∧ u.integer w c.ref = .ok v := by
  let u := setReg t label m (.int w v)
  have done : [Instruction.bind (tmp label m) op].foldlM execInstruction t = .ok u := by
    rw [List.foldlM_cons, setReg_exec label m ev]
    rfl
  refine ⟨u, append_run run done, setReg_rep rep _ _ _, Nat.le.step le,
    keep.trans (setReg_keeps _ _ _ _) le, ⟨m, Nat.lt_succ_self _, rfl⟩, ?_⟩
  simp only [bindCode, ty]
  exact setReg_integer _ _ _ _ _

private theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {y : β}
    (ok : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, ok⟩

/-- A successful template evaluation generates a fragment whose LLVM
    operations all succeed. Previous results can still be read when compiling
    a sibling or storing a parallel assignment. -/
theorem compile_sound (e : Scalar w) (label : String) (n : Nat)
    (hs : Represents s size h) (he : e.eval h = .ok v) :
    let c := e.compile label n
    ∃ t, c.body.foldlM execInstruction s = .ok t ∧ Represents t size h ∧ n ≤ c.next ∧
      Keeps label n s t ∧ Fresh label c.next c.ref ∧ t.integer w c.ref = .ok v := by
  induction e generalizing n s v with
  | lit w x =>
    rw [Scalar.eval] at he
    have eq : mask w.bits x = v := Except.ok.inj he
    subst v
    rw [Scalar.compile]
    exact bindCode_sound (List.foldlM_nil) hs (Nat.le_refl _) (fun _ _ => rfl) rfl rfl
  | @bin w op a b ia ib =>
    rw [Scalar.eval] at he
    obtain ⟨x, ax, hx⟩ := bind_ok he
    obtain ⟨y, by', hxy⟩ := bind_ok hx
    obtain ⟨t, rx, ht, lx, kx, fx, vx⟩ := ia n hs ax
    obtain ⟨u, ry, hu, ly, ky, _, vy⟩ := ib (a.compile label n).next ht by'
    have vx' := ky.integer fx vx
    rw [Scalar.compile]
    refine bindCode_sound (append_run rx ry) hu (Nat.le_trans lx ly) (kx.trans ky lx) rfl ?_
    simp [evalOp, vx', vy, hxy, bind, Except.bind, pure, Except.pure]
  | @cmp w pred a b ia ib =>
    rw [Scalar.eval] at he
    obtain ⟨x, ax, hx⟩ := bind_ok he
    obtain ⟨y, by', hxy⟩ := bind_ok hx
    have eq : truth (evalPred pred w x y) = v := Except.ok.inj hxy
    subst v
    obtain ⟨t, rx, ht, lx, kx, fx, vx⟩ := ia n hs ax
    obtain ⟨u, ry, hu, ly, ky, _, vy⟩ := ib (a.compile label n).next ht by'
    have vx' := ky.integer fx vx
    rw [Scalar.compile]
    refine bindCode_sound (append_run rx ry) hu (Nat.le_trans lx ly) (kx.trans ky lx) rfl ?_
    simp [evalOp, vx', vy, bind, Except.bind, pure, Except.pure]
  | @mux w c a b ic ia ib =>
    rw [Scalar.eval] at he
    obtain ⟨bit, cb, hc⟩ := bind_ok he
    obtain ⟨x, ax, hx⟩ := bind_ok hc
    obtain ⟨y, by', hxy⟩ := bind_ok hx
    have eq : (if bit != 0 then x else y) = v := Except.ok.inj hxy
    subst v
    let cc := c.compile label n
    obtain ⟨t, rc, ht, lc, kc, fc, vc⟩ := ic n hs cb
    obtain ⟨u, rx, hu, lx, kx, fx, vx⟩ := ia cc.next ht ax
    obtain ⟨z, ry, hz, ly, ky, _, vy⟩ := ib (a.compile label cc.next).next hu by'
    have vx' := ky.integer fx vx
    have vc' := (kx.trans ky lx).integer fc vc
    rw [Scalar.compile]
    refine bindCode_sound (append_run (append_run rc rx) ry) hz
      (Nat.le_trans lc (Nat.le_trans lx ly)) (kc.trans (kx.trans ky lx) lc) rfl ?_
    simp [cc, evalOp, vx', vc', vy, bind, Except.bind, pure, Except.pure]
  | @resize src dst signed arg ih =>
    rw [Scalar.eval] at he
    obtain ⟨x, ax, hx⟩ := bind_ok he
    have eq : (if src.bits = dst.bits then x else
        if dst.bits < src.bits then mask dst.bits x else
        if signed then mask dst.bits (signExtend src.bits x) else x) = v := Except.ok.inj hx
    subst v
    rw [Scalar.compile]
    by_cases same : src.bits = dst.bits
    · have widths : src = dst := by
        cases src; cases dst; congr
      subst dst
      simpa only [ite_true] using ih n hs ax
    obtain ⟨t, run, rep, le, keep, _, read⟩ := ih n hs ax
    simp only [same, ↓reduceIte]
    by_cases shrink : dst.bits < src.bits
    · simp only [shrink, ↓reduceIte]
      refine bindCode_sound run rep le keep rfl ?_
      simp [evalOp, shrink, read, bind, Except.bind, pure, Except.pure]
    have grow : src.bits < dst.bits := by omega
    cases signed <;> simp only [shrink, Bool.false_eq_true, ↓reduceIte]
    · refine bindCode_sound run rep le keep rfl ?_
      simp [evalOp, grow, read, bind, Except.bind, pure, Except.pure]
    · refine bindCode_sound run rep le keep rfl ?_
      simp [evalOp, grow, read, bind, Except.bind, pure, Except.pure]
  | read a ih =>
    rw [Scalar.eval] at he
    obtain ⟨i, ai, hi⟩ := bind_ok he
    have cell : h i.toNat = some v := by
      cases hcell : h i.toNat with
      | none => simp [hcell, throw, MonadExcept.throw] at hi
      | some x =>
        rw [hcell] at hi
        exact congrArg some (Except.ok.inj hi)
    obtain ⟨t, run, rep, le, keep, _, read⟩ := ih n hs ai
    obtain ⟨cells, found, agree⟩ := rep.memory
    rw [agree i.toNat] at cell
    split at cell
    case isFalse => contradiction
    rename_i lt
    let m := (a.compile label n).next
    let p : Pointer := ⟨.arena, ↑i.toNat⟩
    let u := setReg t label m (.ptr p)
    have addr : [Instruction.bind (tmp label m)
        (.gepDyn .i64 arenaRef (a.compile label n).ref)].foldlM execInstruction t = .ok u := by
      rw [List.foldlM_cons, setReg_exec label m (gep_eval rep read lt)]
      rfl
    have ptr : u.pointer ⟨tmp label m, .ptr⟩ = .ok p := setReg_pointer _ _ _ _
    have checked : checkedAccess u p .i64 = .ok ⟨.i64, size, cells⟩ := by
      have mem : u.memory[Buffer.arena]? = some ⟨.i64, size, cells⟩ := found
      simp [checkedAccess, p, allocation, mem, lt, bind, Except.bind, pure, Except.pure]
    rw [Scalar.compile]
    refine bindCode_sound (append_run run addr) (setReg_rep rep _ _ _) (Nat.le.step le)
      (keep.trans (setReg_keeps _ _ _ _) le) rfl ?_
    change evalOp u (.load .i64 ⟨tmp label m, .ptr⟩) = .ok (.int w64 v, u)
    simp [evalOp, ptr, checked, bind, Except.bind, pure, Except.pure]
    simp [p, cell, Element.width]

end Silmaril.Proofs.Machine.BNIL.Simulation
