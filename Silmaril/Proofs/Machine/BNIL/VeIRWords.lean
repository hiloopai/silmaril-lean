module

public import Silmaril.Machine.BNIL.VeIR

public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

theorem veir_toNat_of_lt {n : Nat} (h : n < 2^64) : n.toUInt64.toNat = n := by
  change (UInt64.ofNat n).toNat = n
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem mask_toNat (w : Width) (v : UInt64) : (mask w.bits v).toNat = v.toNat % 2^w.bits := by
  have bound : 2^w.bits - 1 < 2^64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) w.bounded
    have positive : 0 < 2^w.bits := Nat.two_pow_pos _
    omega
  rw [mask, UInt64.toNat_and, veir_toNat_of_lt bound, Nat.and_two_pow_sub_one_eq_mod]

theorem veir_mask_small (w : Width) (v : UInt64) (h : v.toNat < 2^w.bits) :
    mask w.bits v = v :=
  UInt64.toNat_inj.mp (by rw [mask_toNat, Nat.mod_eq_of_lt h])

theorem veir_nonshift_binop (op : Binary) (w : Width) (a b : UInt64)
    (hcmp : op.comparison = false) (hshift : (VeIR.opcode op).isShift = false) :
    evalBin (VeIR.opcode op) w a b = .ok (evalBinary op w.bits a b) := by
  cases op <;> simp_all [Binary.comparison, VeIR.opcode, BinOp.isShift, evalBin, evalBinary]

theorem veir_icmp_sound (op : Binary) (w : Width) (a b : UInt64)
    (hcmp : op.comparison = true) :
    truth (evalPred (VeIR.predicate op) w a b) = evalBinary op w.bits a b := by
  cases op <;> first | rfl | cases hcmp

/-- The primitive unsigned and signed extensions and truncation agree with
    the source cast on an already-evaluated canonical operand. -/
theorem veir_cast_sound (s : VeIRCore.State) (kind : Cast) (arg : Ref)
    (src dst : Width) (v : UInt64) (read : s.integer src arg = .ok v)
    (canonical : v.toNat < 2^src.bits)
    (direction : match kind with | .trunc => dst.bits < src.bits | _ => src.bits < dst.bits) :
    evalOp s (match kind with
        | .trunc => .trunc src dst arg
        | .zext => .zext src dst arg
        | .sext => .sext src dst arg) =
      .ok (.int dst (mask dst.bits (match kind with | .sext => signExtend src.bits v | _ => v)), s) := by
  cases kind with
  | zext =>
    have grow : src.bits < dst.bits := direction
    have fits := Nat.lt_of_lt_of_le canonical (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt grow))
    simp [evalOp, read, grow, veir_mask_small dst v fits, bind, Except.bind] <;> rfl
  | sext =>
    have grow : src.bits < dst.bits := direction
    simp [evalOp, read, grow, bind, Except.bind] <;> rfl
  | trunc =>
    have shrink : dst.bits < src.bits := direction
    simp [evalOp, read, shrink, bind, Except.bind] <;> rfl

theorem llvm_shift_ub (op : BinOp) (w : Width) (a b : UInt64)
    (hop : op.isShift = true) (hcount : w.bits ≤ b.toNat) :
    evalBin op w a b = .error "LLVM shift UB" := by
  simp [evalBin, hop, hcount]

theorem veir_shift_fast_safe (op : BinOp) (w rw : Width) (a b : UInt64)
    (hfast : VeIR.shortShift rw.bits w.bits = true) :
    ∃ v, evalBin op w a (mask rw.bits b) = .ok v := by
  have hp : 2^rw.bits ≤ w.bits := by
    simpa [VeIR.shortShift, Nat.shiftLeft_eq] using (Bool.and_eq_true_iff.mp hfast).2
  have hc : (mask rw.bits b).toNat < w.bits := by
    rw [mask_toNat]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hp
  simp [evalBin, Nat.not_le_of_lt hc]

/-- The fast path passes its canonical count unchanged to the LLVM operation. -/
theorem veir_shift_fast_sound (op : Binary) (w rw : Width) (a b : UInt64)
    (hop : op = .shl ∨ op = .lshr ∨ op = .ashr)
    (hfast : VeIR.shortShift rw.bits w.bits = true) :
    evalBin (VeIR.opcode op) w a (mask rw.bits b) = .ok (shift op w.bits a (mask rw.bits b)) := by
  have hp : 2^rw.bits ≤ w.bits := by
    simpa [Nat.shiftLeft_eq] using (Bool.and_eq_true_iff.mp hfast).2
  have hc : ¬w.bits ≤ (mask rw.bits b).toNat := by
    rw [mask_toNat]
    exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hp)
  rcases hop with rfl | rfl | rfl <;> simp [evalBin, shift, VeIR.opcode, BinOp.isShift, hc]

/-- The slow path selects zero for an out-of-range count before truncating the
    count to the operation width. The shift itself succeeds in both cases. -/
theorem veir_shift_guarded_safe (op : BinOp) (w : Width) (a count : UInt64) :
    let inRange := evalPred .ult w64 count w.bits.toUInt64
    let safe := if inRange then count else 0
    mask w.bits safe = safe ∧ (∃ v, evalBin op w a safe = .ok v) := by
  have hw : w.bits < 2^64 := by have := w.bounded; omega
  have bound : (if evalPred .ult w64 count w.bits.toUInt64 then count else 0).toNat < w.bits := by
    simp only [evalPred, UInt64.lt_iff_toNat_lt, veir_toNat_of_lt hw]
    split
    · exact of_decide_eq_true (by assumption)
    · simpa using w.positive
  have powBound : w.bits ≤ 2^w.bits := by
    induction w.bits with
    | zero => simp
    | succ n ih =>
      have : 0 < 2^n := Nat.two_pow_pos _
      rw [Nat.pow_succ]
      omega
  exact ⟨veir_mask_small _ _ (Nat.lt_of_lt_of_le bound powBound), by
    simp [evalBin, Nat.not_le_of_lt bound]⟩

private theorem sign_bit64 (v : UInt64) : decide (v.toInt64 < 0) = v.toNat.testBit 63 := by
  simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  change decide (v.toInt64.toBitVec.toInt < 0) = _
  rw [UInt64.toBitVec_toInt64, ← BitVec.msb_eq_toInt, BitVec.msb_eq_getLsbD_last]
  rfl

private theorem not_top_bit (x : UInt64) : (~~~x).toNat.testBit 63 = !x.toNat.testBit 63 := by
  simp only [← UInt64.toNat_toBitVec]
  change (~~~x).toBitVec.getLsbD 63 = !x.toBitVec.getLsbD 63
  rw [UInt64.toBitVec_not, BitVec.getLsbD_not]
  rfl

private theorem signExtend_zero (w : Width) : signExtend w.bits 0 = 0 := by
  simp [signExtend]

private theorem signed_negative (w : Width) (a : UInt64) (h : a.toNat < 2^w.bits) :
    evalPred .slt w a 0 = a.toNat.testBit (w.bits - 1) := by
  change decide ((signExtend w.bits a).toInt64 < (signExtend w.bits 0).toInt64) = _
  rw [signExtend_zero, show (0 : UInt64).toInt64 = 0 from rfl, sign_bit64]
  by_cases h64 : w.bits = 64
  · have hmask : mask 64 (~~~(0 : UInt64)) = ~~~(0 : UInt64) := by
      exact veir_mask_small w64 _ (UInt64.toNat_lt _)
    rw [h64, signExtend, hmask]
    split <;> simp
  have hp : w.bits ≤ 63 := by have := w.bounded; omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have ha : a.toNat.testBit 63 = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h hpow)
  have hm : (mask w.bits (~~~(0 : UInt64))).toNat.testBit 63 = false := by
    apply Nat.testBit_lt_two_pow
    rw [mask_toNat]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hpow
  cases ht : a.toNat.testBit (w.bits - 1) <;>
    simp only [signExtend, ht, Bool.false_eq_true, ite_false, ite_true, UInt64.toNat_or,
      Nat.testBit_or, ha, not_top_bit, hm, Bool.not_false, Bool.false_or]

/-- Recombine the slow path's checked LLVM shift with its overshift result.
    The count corresponds to the zero-extended right operand. -/
theorem veir_shift_guarded_sound (op : Binary) (w : Width) (a count : UInt64)
    (hop : op = .shl ∨ op = .lshr ∨ op = .ashr) (ha : a.toNat < 2^w.bits) :
    let inRange := evalPred .ult w64 count w.bits.toUInt64
    let safe := mask w.bits (if inRange then count else 0)
    let overshift := if VeIR.opcode op = .ashr ∧ evalPred .slt w a 0 = true then
      mask w.bits (~~~0) else 0
    (evalBin (VeIR.opcode op) w a safe).map (fun v => if inRange then v else overshift) =
      .ok (shift op w.bits a count) := by
  have hw : w.bits < 2^64 := by have := w.bounded; omega
  have hs := (veir_shift_guarded_safe (VeIR.opcode op) w a count).1
  dsimp only at hs ⊢
  rw [hs]
  have hr : evalPred .ult w64 count w.bits.toUInt64 = decide (count.toNat < w.bits) := by
    simp only [evalPred, UInt64.lt_iff_toNat_lt, veir_toNat_of_lt hw]
  rw [hr]
  by_cases hc : count.toNat < w.bits
  · have hnot := Nat.not_le_of_lt hc
    rcases hop with rfl | rfl | rfl <;>
      simp [VeIR.opcode, evalBin, BinOp.isShift, shift, hc, hnot, Except.map]
  · have hle := Nat.le_of_not_gt hc
    have sign := signed_negative w a ha
    have shl : (Binary.shl == Binary.ashr) = false := rfl
    have lshr : (Binary.lshr == Binary.ashr) = false := rfl
    have ashr : (Binary.ashr == Binary.ashr) = true := rfl
    rcases hop with rfl | rfl | rfl <;>
      simp [VeIR.opcode, evalBin, BinOp.isShift, shift, hc, hle, Nat.not_le_of_lt w.positive,
        Except.map, sign, shl, lshr, ashr]

theorem veir_except_bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {y : β}
    (h : (x >>= k) = .ok y) : ∃ v, x = .ok v ∧ k v = .ok y := by
  cases x with
  | error msg => cases h
  | ok v => exact ⟨v, rfl, h⟩

theorem veir_mask_bound (bits : Nat) (v : UInt64) : (mask bits v).toNat < 2^bits := by
  by_cases positive : 0 < bits
  · by_cases small : bits ≤ 64
    · rw [mask_toNat ⟨bits, positive, small⟩ v]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega))
  · have zero : bits = 0 := by omega
    subst bits
    simp [mask]

private theorem rightShift_bound {bits : Nat} {a : UInt64} (b : UInt64) (fits : a.toNat < 2^bits) :
    (a >>> b).toNat < 2^bits := by
  rw [UInt64.toNat_shiftRight]
  exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) fits

private theorem shift_bound (op : Binary) (width : Nat) (a b : UInt64) (fits : a.toNat < 2^width) :
    (shift op width a b).toNat < 2^width := by
  unfold shift
  split
  · split
    · exact veir_mask_bound _ _
    · exact Nat.two_pow_pos _
  · cases op <;> first | exact veir_mask_bound _ _ | exact rightShift_bound _ fits

private theorem truth_bound (bit : Bool) : (truth bit).toNat < 2^1 := by cases bit <;> decide

private theorem binary_bound (op : Binary) (width : Nat) (a b : UInt64)
    (left : a.toNat < 2^width)
    (right : (op == .shl || op == .lshr || op == .ashr) = false → b.toNat < 2^width) :
    (evalBinary op width a b).toNat < 2^(if op.comparison then 1 else width) := by
  cases op
  case add | sub => exact veir_mask_bound _ _
  case shl | lshr | ashr => exact shift_bound _ _ _ _ left
  case and =>
    change (a &&& b).toNat < 2^width
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left left
  case or =>
    change (a ||| b).toNat < 2^width
    rw [UInt64.toNat_or]
    exact Nat.or_lt_two_pow left (right rfl)
  case xor =>
    change (a ^^^ b).toNat < 2^width
    rw [UInt64.toNat_xor]
    exact Nat.xor_lt_two_pow left (right rfl)
  all_goals exact truth_bound _

/-- Successful source evaluation gives the canonical unsigned representative
    at the expression's own width, including narrow shift counts. -/
theorem veir_source_eval_canonical (locals : Nat) (vars : Array (Option UInt64)) (e : Expr) (v : UInt64)
    (valid : e.validate locals = .ok ()) (evaluated : eval vars e = .ok v) : v.toNat < 2^e.width := by
  induction e generalizing v with
  | literal bits n =>
    change Except.ok (mask bits n) = Except.ok v at evaluated
    cases Except.ok.inj evaluated
    exact veir_mask_bound _ _
  | var width slot =>
    change (match vars[slot]? with
      | some (some raw) => Except.ok (mask width raw)
      | _ => Except.error s!"read of undefined local {slot}") = .ok v at evaluated
    split at evaluated <;> try contradiction
    cases Except.ok.inj evaluated
    exact veir_mask_bound _ _
  | unary code arg ih =>
    cases code
    rw [eval] at evaluated
    obtain ⟨w, _, eq⟩ := veir_except_bind_ok evaluated
    change Except.ok (mask arg.width (~~~w)) = .ok v at eq
    cases Except.ok.inj eq
    exact veir_mask_bound _ _
  | cast kind width arg ih =>
    rw [eval] at evaluated
    obtain ⟨w, _, eq⟩ := veir_except_bind_ok evaluated
    change Except.ok (mask width (if kind == .sext then signExtend arg.width w else w)) = .ok v at eq
    cases Except.ok.inj eq
    exact veir_mask_bound _ _
  | binary op lhs rhs leftIH rightIH =>
    rw [Expr.validate] at valid
    obtain ⟨⟨⟩, leftValid, valid⟩ := veir_except_bind_ok valid
    obtain ⟨⟨⟩, rightValid, valid⟩ := veir_except_bind_ok valid
    rw [eval] at evaluated
    obtain ⟨a, left, evaluated⟩ := veir_except_bind_ok evaluated
    obtain ⟨b, right, eq⟩ := veir_except_bind_ok evaluated
    change Except.ok (evalBinary op lhs.width a b) = .ok v at eq
    cases Except.ok.inj eq
    apply binary_bound _ _ _ _ (leftIH _ leftValid left)
    intro nonshift
    simp only [nonshift, Bool.false_or] at valid
    have widths : lhs.width = rhs.width := by
      by_cases equal : lhs.width = rhs.width
      · exact equal
      · simp [equal] at valid
    exact widths ▸ rightIH _ rightValid right
  | select cond yes no condIH yesIH noIH =>
    rw [Expr.validate] at valid
    obtain ⟨⟨⟩, _, valid⟩ := veir_except_bind_ok valid
    obtain ⟨⟨⟩, yesValid, valid⟩ := veir_except_bind_ok valid
    obtain ⟨⟨⟩, noValid, valid⟩ := veir_except_bind_ok valid
    have widths : yes.width = no.width := by
      by_cases equal : yes.width = no.width
      · exact equal
      · simp [equal] at valid
    rw [eval] at evaluated
    obtain ⟨_, _, evaluated⟩ := veir_except_bind_ok evaluated
    split at evaluated
    · exact yesIH _ yesValid evaluated
    · exact widths ▸ noIH _ noValid evaluated

private theorem except_bind_error {α β : Type} {x : Except String α} {f : α → Except String β} {msg : String}
    (h : (x >>= f) = .error msg) : x = .error msg ∨ ∃ v, x = .ok v ∧ f v = .error msg := by
  cases x with
  | ok v => exact .inr ⟨v, rfl, h⟩
  | error err =>
    have same : err = msg := Except.error.inj (show (Except.error err : Except String β) = .error msg from h)
    exact .inl (congrArg Except.error same)

/-- All source expression failures come from a read of an undefined local.
    The select case only recurses into the branch chosen by the condition. -/
theorem veir_source_eval_error (vars : Array (Option UInt64)) (e : Expr) (msg : String)
    (failed : eval vars e = .error msg) :
    ∃ slot : Nat, (∀ v, vars[slot]? ≠ some (some v)) ∧ msg = s!"read of undefined local {slot}" := by
  induction e with
  | literal width value => cases failed
  | var width slot =>
    rw [eval] at failed
    cases look : vars[slot]? with
    | none =>
      rw [look] at failed
      exact ⟨slot, by simp [look], (Except.error.inj (show (Except.error _ : Except String UInt64) = Except.error msg from failed)).symm⟩
    | some inner =>
      cases inner with
      | none =>
        rw [look] at failed
        exact ⟨slot, by simp [look], (Except.error.inj (show (Except.error _ : Except String UInt64) = Except.error msg from failed)).symm⟩
      | some value =>
        rw [look] at failed
        cases failed
  | unary op arg ih =>
    cases op
    rw [eval] at failed
    rcases except_bind_error failed with err | ⟨_, _, impossible⟩
    · exact ih err
    · cases impossible
  | cast kind width arg ih =>
    rw [eval] at failed
    rcases except_bind_error failed with err | ⟨_, _, impossible⟩
    · exact ih err
    · cases impossible
  | binary op lhs rhs leftIH rightIH =>
    rw [eval] at failed
    rcases except_bind_error failed with err | ⟨_, _, failed⟩
    · exact leftIH err
    · rcases except_bind_error failed with err | ⟨_, _, impossible⟩
      · exact rightIH err
      · cases impossible
  | select cond yes no condIH yesIH noIH =>
    rw [eval] at failed
    rcases except_bind_error failed with err | ⟨_, _, failed⟩
    · exact condIH err
    · split at failed
      · exact yesIH failed
      · exact noIH failed

end Silmaril.Proofs.Machine.BNIL.VeIRSound
