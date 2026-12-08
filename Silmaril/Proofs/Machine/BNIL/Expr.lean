module

public import Silmaril.Proofs.Machine.BNIL.VeIRSound
public import Silmaril.Machine.BNIL.VeIRExpr
public import Silmaril.Proofs.Machine.BNIL.Plan

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL VeIRCore VeIRSound VeIR.Plan

private theorem bind_ok {α β : Type} {x : Except String α}
    {k : α → Except String β} {y : β} (h : x >>= k = .ok y) :
    ∃ v, x = .ok v ∧ k v = .ok y := by
  cases x with
  | error => cases h
  | ok v => exact ⟨v, rfl, h⟩

private theorem width_ok {locals : Nat} {e : Expr} (h : e.validate locals = .ok ()) :
    0 < e.width ∧ e.width ≤ 64 := by
  induction e with
  | literal w v =>
    simp only [Expr.width]
    by_cases hw : 0 < w ∧ w ≤ 64
    · exact hw
    · simp [Expr.validate, hw] at h
  | var w slot =>
    simp only [Expr.width]
    by_cases hw : 0 < w ∧ w ≤ 64
    · exact hw
    · simp [Expr.validate, hw] at h
  | unary _ _ ih => exact ih h
  | cast kind w arg _ =>
    rw [Expr.validate] at h
    obtain ⟨⟨⟩, _, h⟩ := bind_ok h
    by_cases hw : 0 < w ∧ w ≤ 64
    · exact hw
    · simp [hw, bind, Except.bind] at h
  | binary op lhs rhs l _ =>
    rw [Expr.validate] at h
    obtain ⟨⟨⟩, hl, _⟩ := bind_ok h
    rw [Expr.width]
    split
    · decide
    · exact l hl
  | select cond yes no _ yh _ =>
    rw [Expr.validate] at h
    obtain ⟨⟨⟩, _, h⟩ := bind_ok h
    obtain ⟨⟨⟩, hy, _⟩ := bind_ok h
    exact yh hy

private theorem mask_fits (w : Width) (x : UInt64) (h : x.toNat < 2^w.bits) :
    mask w.bits x = x := by
  have hmax := Nat.pow_le_pow_right (by decide : 0 < 2) w.bounded
  have hm : 2^w.bits - 1 < 2^64 := by omega
  change x &&& UInt64.ofNat (2^w.bits - 1) = x
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

private theorem mask_sign (bits : Nat) (x : UInt64) :
    mask bits (signExtend bits x) = mask bits x := by
  unfold signExtend
  split
  · have dist (a b c : UInt64) : (a ||| b) &&& c = (a &&& c) ||| (b &&& c) := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_and, UInt64.toNat_or, Nat.and_or_distrib_right]
    have all (m : UInt64) : ~~~(0 : UInt64) &&& m = m :=
      (UInt64.and_comm _ _).trans UInt64.and_neg_one
    simp only [mask, all, dist, UInt64.not_and_self, UInt64.or_zero]
  · rfl

private theorem xor_ones (w : Width) (x : UInt64) (h : x.toNat < 2^w.bits) :
    x ^^^ mask w.bits (~~~0) = mask w.bits (~~~x) := by
  have dist : mask w.bits (x ^^^ ~~~0) = mask w.bits x ^^^ mask w.bits (~~~0) := by
    apply UInt64.toNat_inj.mp
    simp only [mask, UInt64.toNat_and, UInt64.toNat_xor, Nat.and_xor_distrib_right]
  rw [UInt64.xor_not, UInt64.xor_zero, mask_fits w x h] at dist
  exact dist.symm


/-- An expression failure denotes a demanded uninitialized local. It cannot
    be confused with exhaustion of the source instruction budget. -/
theorem eval_error_ne_fuel {vars : Array (Option UInt64)} {e : Expr} {msg : String}
    (he : eval vars e = .error msg) : msg ≠ "instruction budget exhausted" := by
  induction e with
  | literal => cases he
  | var w slot =>
    rw [eval] at he
    split at he
    · cases he
    · change Except.error ("read of undefined local " ++ toString slot) = Except.error msg at he
      cases Except.error.inj he
      intro eq
      have heads := congrArg (fun (s : String) => s.toList.head?) eq
      rw [String.toList_append] at heads
      change some 'r' = some 'i' at heads
      contradiction
  | unary op arg ih =>
    cases op
    rw [eval] at he
    cases h : eval vars arg with
    | ok => rw [h] at he; cases he
    | error err =>
      rw [h] at he
      cases Except.error.inj he
      exact ih h
  | cast _ _ arg ih =>
    rw [eval] at he
    cases h : eval vars arg with
    | ok => rw [h] at he; cases he
    | error err =>
      rw [h] at he
      cases Except.error.inj he
      exact ih h
  | binary op a b left right =>
    rw [eval] at he
    cases ha : eval vars a with
    | error =>
      rw [ha] at he
      cases Except.error.inj he
      exact left ha
    | ok =>
      rw [ha] at he
      cases hb : eval vars b with
      | error =>
        rw [hb] at he
        cases Except.error.inj he
        exact right hb
      | ok => rw [hb] at he; cases he
  | select c y n cond yes no =>
    rw [eval] at he
    cases hc : eval vars c with
    | error =>
      rw [hc] at he
      cases Except.error.inj he
      exact cond hc
    | ok v =>
      rw [hc] at he
      change (if v != 0 then eval vars y else eval vars n) = _ at he
      split at he
      · exact yes he
      · exact no he

private theorem width_bits {n : Nat} (h : 0 < n ∧ n ≤ 64) : (exprWidth n).bits = n := by
  simp [exprWidth, h]

private theorem resize_same {s t : Width} {h : Heap} {x : Scalar s} {v : UInt64}
    (ev : x.eval h = .ok v) (bits : s.bits = t.bits) (signed : Bool) :
    (Scalar.resize t signed x).eval h = .ok v := by
  rw [Scalar.eval, ev]
  simp [bits, bind, Except.bind]
  rfl

private theorem resize_word {s : Width} {h : Heap} {x : Scalar s} {v : UInt64}
    (ev : x.eval h = .ok v) : (Scalar.resize w64 false x).eval h = .ok v := by
  rw [Scalar.eval, ev]
  have le : ¬ w64.bits < s.bits := Nat.not_lt_of_ge s.bounded
  simp [le, bind, Except.bind]
  rfl

private theorem resize_small {s t : Width} {h : Heap} {x : Scalar s} {v : UInt64}
    (ev : x.eval h = .ok v) (fits : mask t.bits v = v) :
    (Scalar.resize t false x).eval h = .ok v := by
  rw [Scalar.eval, ev]
  simp [fits, bind, Except.bind]
  rfl

private theorem resize_from_word {dst : Width} {h : Heap} {x : Word} {v : UInt64}
    (ev : x.eval h = .ok v) :
    (Scalar.resize dst false x).eval h = .ok (mask dst.bits v) := by
  rw [Scalar.eval, ev]
  by_cases same : w64.bits = dst.bits
  · have fits : v.toNat < 2^dst.bits := same ▸ UInt64.toNat_lt _
    rw [mask_fits _ _ fits]
    simp [same, bind, Except.bind]
    rfl
  · have shrink : dst.bits < w64.bits := Nat.lt_of_le_of_ne dst.bounded (Ne.symm same)
    simp [same, shrink, bind, Except.bind]
    rfl

private theorem eval_shift {w r : Width} {x : Scalar w} {y : Scalar r} {a b : UInt64} {h : Heap}
    (op : Binary) (hop : op = .shl ∨ op = .lshr ∨ op = .ashr)
    (ha : x.eval h = .ok a) (hb : y.eval h = .ok b)
    (ac : a.toNat < 2^w.bits) (bc : b.toNat < 2^r.bits) :
    (checkedShift (VeIR.opcode op) x y).eval h = .ok (shift op w.bits a b) := by
  unfold checkedShift
  split
  next fast =>
    have le : 2^r.bits ≤ w.bits := by
      simpa [Nat.shiftLeft_eq] using (Bool.and_eq_true_iff.mp fast).2
    have pow : w.bits ≤ 2^w.bits := by
      induction w.bits with
      | zero => simp
      | succ n ih =>
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos n
        omega
    have fit := mask_fits w b (Nat.lt_of_lt_of_le bc (Nat.le_trans le pow))
    rw [Scalar.eval, ha, resize_small hb fit]
    have sound := veir_shift_fast_sound op w r a b hop fast
    rw [mask_fits _ _ bc] at sound
    exact sound
  next =>
    let inside := evalPred .ult w64 b w.bits.toUInt64
    let safe := if inside then b else 0
    have c := eval_num h w.bits
    have zero : (Scalar.lit w 0).eval h = .ok 0 := by simp [Scalar.eval, mask]; rfl
    have range : (Scalar.cmp .ult (.resize w64 false y) (num w.bits)).eval h =
        .ok (truth inside) := by rw [Scalar.eval, resize_word hb, c]; rfl
    have ok (p : Bool) : (truth p != 0) = p := by cases p <;> decide
    have safeEval :
        (Scalar.mux (.cmp .ult (.resize w64 false y) (num w.bits)) (.resize w64 false y)
          (num 0)).eval h = .ok safe := by
      rw [Scalar.eval, range, resize_word hb, show (num 0).eval h = .ok 0 from rfl]
      change Except.ok (if truth inside != 0 then b else 0) = Except.ok safe
      rw [ok]
    let fill := if VeIR.opcode op = .ashr ∧ evalPred .slt w a 0 = true then
      mask w.bits (~~~0) else 0
    have other :
        (if VeIR.opcode op = .ashr then
            Scalar.mux (.cmp .slt x (.lit w 0)) (.lit w (~~~0)) (.lit w 0)
          else .lit w 0).eval h = .ok fill := by
      split
      next eq =>
        have neg : (Scalar.cmp .slt x (.lit w 0)).eval h = .ok (truth (evalPred .slt w a 0)) := by
          rw [Scalar.eval, ha, zero]; rfl
        rw [Scalar.eval, neg, zero, Scalar.eval]
        simp only [fill, eq, true_and, bind, Except.bind, pure, Except.pure, ok]
      next ne => simpa [fill, ne] using zero
    rw [Scalar.eval, range, other, Scalar.eval, ha, resize_from_word safeEval]
    have sound := veir_shift_guarded_sound op w a b hop ac
    cases sh : evalBin (VeIR.opcode op) w a (mask w.bits safe) with
    | error err =>
      change (evalBin (VeIR.opcode op) w a (mask w.bits safe)).map
        (fun v => if inside then v else fill) = _ at sound
      rw [sh] at sound
      cases sound
    | ok v =>
      change (evalBin (VeIR.opcode op) w a (mask w.bits safe)).map
        (fun v => if inside then v else fill) = _ at sound
      rw [sh] at sound
      simp only [bind, Except.bind, pure, Except.pure, sh, ok]
      exact sound

private theorem eval_binary {l r : Nat} {x : Scalar (exprWidth l)} {y : Scalar (exprWidth r)}
    {a b : UInt64} {h : Heap} (op : Binary)
    (wl : 0 < l ∧ l ≤ 64) (wr : 0 < r ∧ r ≤ 64)
    (equal : (op == .shl || op == .lshr || op == .ashr) = false → l = r)
    (ha : x.eval h = .ok a) (hb : y.eval h = .ok b)
    (ac : a.toNat < 2^l) (bc : b.toNat < 2^r) :
    (binaryCode op l r x y).eval h = .ok (evalBinary op l a b) := by
  have same (hs : (VeIR.opcode op).isShift = false) : (exprWidth r).bits = (exprWidth l).bits := by
    rw [width_bits wl, width_bits wr]
    exact (equal (by cases op <;> first | rfl | cases hs)).symm
  unfold binaryCode
  dsimp only
  split
  next cmp =>
    apply resize_same _ (by rw [ite_eq_left cmp]; rfl) false
    have ns : (VeIR.opcode op).isShift = false := by cases op <;> first | rfl | cases cmp
    rw [Scalar.eval, ha, resize_same hb (same ns)]
    have ok := veir_icmp_sound op (exprWidth l) a b cmp
    rw [width_bits wl] at ok
    exact congrArg Except.ok ok
  next notCmp =>
    split
    next shift =>
      apply resize_same _ (by rw [ite_eq_right notCmp]) false
      have isShift : op = .shl ∨ op = .lshr ∨ op = .ashr := by
        cases op <;> cases shift <;> simp
      have result := eval_shift op isShift ha hb
        (by rw [width_bits wl]; exact ac) (by rw [width_bits wr]; exact bc)
      rw [width_bits wl] at result
      rcases isShift with rfl | rfl | rfl <;> exact result
    next ns =>
      apply resize_same _ (by rw [ite_eq_right notCmp]) false
      have ne := Bool.eq_false_iff.mpr ns
      rw [Scalar.eval, ha, resize_same hb (same ne)]
      have ok := veir_nonshift_binop op (exprWidth l) a b (Bool.eq_false_iff.mpr notCmp) ne
      rw [width_bits wl] at ok
      exact ok

private theorem eval_cast {src dst : Width} {h : Heap} {x : Scalar src} {a : UInt64}
    (signed : Bool) (ha : x.eval h = .ok a) (ac : a.toNat < 2^src.bits)
    (direction : signed → src.bits ≤ dst.bits) :
    (Scalar.resize dst signed x).eval h =
      .ok (mask dst.bits (if signed then signExtend src.bits a else a)) := by
  by_cases same : src.bits = dst.bits
  · rw [resize_same ha same]
    rw [← same]
    cases signed <;> simp [mask_sign, mask_fits src a ac]
  rw [Scalar.eval, ha]
  by_cases shrink : dst.bits < src.bits
  · have uns : signed = false := Bool.eq_false_iff.mpr fun eq => Nat.not_le_of_lt shrink (direction eq)
    simp [same, shrink, uns, bind, Except.bind, pure, Except.pure]
  · have canonical := mask_fits dst a (Nat.lt_of_lt_of_le ac
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt shrink)))
    cases signed <;> simp [same, shrink, bind, Except.bind, pure, Except.pure, canonical]

private theorem truth_and (a b : Bool) : truth a &&& truth b = truth (a && b) := by
  cases a <;> cases b <;> decide

private theorem eval_test {e : Expr} {h : Heap} {base : Nat} {v : UInt64}
    (result : (scalar base e).eval h = .ok v) :
    (test base e).eval h = .ok (truth (v != 0)) := by
  have zero : (Scalar.lit (exprWidth e.width) 0).eval h = .ok 0 := by
    simp [Scalar.eval, mask]; rfl
  rw [test, Scalar.eval, result, zero]
  rfl

/-- The completed local array supplies a numerical meaning for every slot,
    even with its validity flag clear. It is a proof device for checking
    speculative operands in the unselected branches of expressions. -/
private def backing (h : Heap) (base n : Nat) : Array (Option UInt64) :=
  Array.ofFn (fun (i : Fin n) => h (valSlot base i.val))

private structure ExprResult (h : Heap) (base : Nat) (vars : Array (Option UInt64))
    (e : Expr) (v : UInt64) : Prop where
  result : (scalar base e).eval h = .ok v
  total : eval (backing h base vars.size) e = .ok v
  valid : (defined base e).eval h = .ok (truth (eval vars e).isOk)
  agree : ∀ w, eval vars e = .ok w → v = w

private theorem ExprResult.canonical {h : Heap} {base : Nat} {vars : Array (Option UInt64)}
    {e : Expr} {v : UInt64} (r : ExprResult h base vars e v)
    (valid : e.validate vars.size = .ok ()) : v.toNat < 2^e.width :=
  veir_source_eval_canonical vars.size _ _ _ valid r.total

private theorem expr_result {heap : Heap} {base : Nat} {vars : Array (Option UInt64)}
    (locals : Locals heap base vars) (bound : base + 2 * vars.size ≤ 2^64)
    (e : Expr) (valid : e.validate vars.size = .ok ()) :
    ∃ v, ExprResult heap base vars e v := by
  induction e with
  | literal bits v =>
    have hw : (exprWidth bits).bits = bits := width_bits (width_ok valid)
    refine ⟨mask bits v, ?_, rfl, rfl, fun _ => Except.ok.inj⟩
    erw [scalar, Scalar.eval, hw]
    rfl
  | var bits slot =>
    have hw : (exprWidth bits).bits = bits := width_bits (width_ok valid)
    have present : slot < vars.size := by
      by_cases lt : slot < vars.size
      · exact lt
      · simp [Expr.validate, lt] at valid
    obtain ⟨v, hv, hi, get⟩ := locals slot present
    have rv := eval_cell (by unfold valSlot; omega) hv
    have ri := eval_cell (by unfold initSlot; omega) hi
    have lookup : (backing heap base vars.size)[slot]? = some (some v) := by
      have len : slot < (backing heap base vars.size).size := by
        simp [backing, present]
      rw [getElem?_pos (backing heap base vars.size) slot len]
      simp [backing, hv]
    refine ⟨mask bits v, ?_, ?_, ?_, ?_⟩
    · erw [scalar, resize_from_word rv, hw]
    · rw [eval, lookup]
      rfl
    · rw [defined, Scalar.eval, ri, show (num 0).eval heap = .ok 0 from rfl, eval,
        getElem?_pos vars slot present, getElem!_pos vars slot present]
      cases vars[slot] <;> rfl
    · intro w he
      rw [eval, getElem?_pos vars slot present] at he
      cases lookup : vars[slot] with
      | none => rw [lookup] at he; cases he
      | some x =>
        rw [lookup] at he
        rw [get x (by rw [getElem!_pos vars slot present, lookup])]
        exact Except.ok.inj he
  | unary op arg ih =>
    cases op
    have ok : arg.validate vars.size = .ok () := valid
    obtain ⟨v, r⟩ := ih ok
    have hw := width_bits (width_ok ok)
    refine ⟨mask arg.width (~~~v), ?_, ?_, ?_, ?_⟩
    · erw [scalar, Scalar.eval, r.result, Scalar.eval]
      change Except.ok (v ^^^ mask (exprWidth arg.width).bits (~~~0)) = _
      rw [xor_ones _ _ (by rw [hw]; exact r.canonical ok), hw]
    · rw [eval, r.total]; rfl
    · rw [defined, r.valid, eval]
      cases eval vars arg <;> rfl
    · intro w he
      rw [eval] at he
      obtain ⟨x, hx, he⟩ := bind_ok he
      rw [r.agree _ hx]
      exact Except.ok.inj he
  | cast kind bits arg ih =>
    have hw : (exprWidth bits).bits = bits := width_bits (width_ok valid)
    rw [Expr.validate] at valid
    obtain ⟨⟨⟩, ok, valid⟩ := bind_ok valid
    obtain ⟨v, r⟩ := ih ok
    have ht := width_bits (width_ok ok)
    have direction : kind == Cast.sext → (exprWidth arg.width).bits ≤ (exprWidth bits).bits := by
      rw [ht, hw]
      cases kind with
      | trunc | zext => intro h; cases h
      | sext =>
        intro _
        by_cases le : arg.width ≤ bits
        · exact le
        · have ne : (Cast.sext == Cast.trunc) = false := rfl
          simp [ne, le, bind, Except.bind] at valid
          split at valid <;> contradiction
    refine ⟨mask bits (if kind == .sext then signExtend arg.width v else v), ?_, ?_, ?_, ?_⟩
    · erw [scalar, eval_cast _ r.result (by rw [ht]; exact r.canonical ok) direction, hw, ht]
    · rw [eval, r.total]; rfl
    · rw [defined, r.valid, eval]
      cases eval vars arg <;> rfl
    · intro w he
      rw [eval] at he
      obtain ⟨x, hx, he⟩ := bind_ok he
      rw [r.agree _ hx]
      exact Except.ok.inj he
  | binary op l r left right =>
    rw [Expr.validate] at valid
    obtain ⟨⟨⟩, hl, valid⟩ := bind_ok valid
    obtain ⟨⟨⟩, hr, valid⟩ := bind_ok valid
    obtain ⟨x, a⟩ := left hl
    obtain ⟨y, b⟩ := right hr
    have equal : (op == .shl || op == .lshr || op == .ashr) = false → l.width = r.width := by
      intro ns
      by_cases eq : l.width = r.width
      · exact eq
      · simp [ns, eq] at valid
    refine ⟨evalBinary op l.width x y, ?_, ?_, ?_, ?_⟩
    · rw [scalar]
      exact eval_binary op (width_ok hl) (width_ok hr) equal a.result b.result
        (a.canonical hl) (b.canonical hr)
    · rw [eval, a.total, b.total]; rfl
    · rw [defined, Scalar.eval, a.valid, b.valid, eval]
      simp only [bind, Except.bind, evalBin, BinOp.isShift, Bool.false_and, Bool.false_eq_true,
        ite_false, truth_and]
      cases eval vars l <;> cases eval vars r <;> rfl
    · intro w he
      rw [eval] at he
      obtain ⟨u, hu, he⟩ := bind_ok he
      obtain ⟨v, hv, he⟩ := bind_ok he
      rw [a.agree _ hu, b.agree _ hv]
      exact Except.ok.inj he
  | select cond yes no condIH yesIH noIH =>
    rw [Expr.validate] at valid
    obtain ⟨⟨⟩, hc, valid⟩ := bind_ok valid
    obtain ⟨⟨⟩, hy, valid⟩ := bind_ok valid
    obtain ⟨⟨⟩, hn, valid⟩ := bind_ok valid
    obtain ⟨cv, c⟩ := condIH hc
    obtain ⟨yv, y⟩ := yesIH hy
    obtain ⟨nv, n⟩ := noIH hn
    have bool : cond.width = 1 := by
      by_cases eq : cond.width = 1
      · exact eq
      · simp [eq] at valid
    have equal : yes.width = no.width := by
      by_cases eq : yes.width = no.width
      · exact eq
      · simp [eq] at valid
    have cb : (exprWidth cond.width).bits = w1.bits := by rw [bool]; rfl
    have nb : (exprWidth no.width).bits = (exprWidth yes.width).bits := by rw [equal]
    refine ⟨if cv != 0 then yv else nv, ?_, ?_, ?_, ?_⟩
    · erw [scalar, Scalar.eval, resize_same c.result cb, y.result, resize_same n.result nb]
      rfl
    · rw [eval, c.total, y.total, n.total]
      simp only [bind, Except.bind]
      split <;> rfl
    · rw [defined, Scalar.eval, c.valid, Scalar.eval, eval_test c.result, y.valid, n.valid, eval]
      have bit (p : Bool) : (truth p != 0) = p := by cases p <;> decide
      simp only [bind, Except.bind, pure, Except.pure, evalBin, BinOp.isShift, Bool.false_and,
        Bool.false_eq_true, ite_false, bit]
      cases he : eval vars cond with
      | error =>
        simp [Except.isOk, Except.toBool, truth]
      | ok value =>
        rw [c.agree _ he]
        cases eq : (value != 0) <;>
          simp [eq, truth_and, Except.isOk, Except.toBool]
    · intro w he
      rw [eval] at he
      obtain ⟨u, hu, he⟩ := bind_ok he
      rw [c.agree _ hu]
      split at he
      next nz => rw [ite_eq_left nz]; exact y.agree _ he
      next z => rw [ite_eq_right z]; exact n.agree _ he

/-- Both circuits evaluate safely, even for a source expression that traps.
    The flag implements demand, and the numeric output agrees whenever the
    source returns a value. -/
theorem expr_sound {heap : Heap} {base : Nat} {vars : Array (Option UInt64)}
    (locals : Locals heap base vars) (bound : base + 2 * vars.size ≤ 2^64)
    (e : Expr) (valid : e.validate vars.size = .ok ()) :
    (defined base e).eval heap = .ok (truth (eval vars e).isOk) ∧
      ∃ v, (word base e).eval heap = .ok v ∧ (∀ w, eval vars e = .ok w → v = w) := by
  obtain ⟨v, r⟩ := expr_result locals bound e valid
  exact ⟨r.valid, v, resize_word r.result, r.agree⟩

theorem defined_eval {heap : Heap} {base : Nat} {vars : Array (Option UInt64)}
    (locals : Locals heap base vars) (bound : base + 2 * vars.size ≤ 2^64)
    (e : Expr) (valid : e.validate vars.size = .ok ()) :
    (defined base e).eval heap = .ok (truth (eval vars e).isOk) :=
  (expr_sound locals bound e valid).1

theorem word_eval {heap : Heap} {base : Nat} {vars : Array (Option UInt64)} {w : UInt64}
    (locals : Locals heap base vars) (bound : base + 2 * vars.size ≤ 2^64)
    (e : Expr) (valid : e.validate vars.size = .ok ()) (he : eval vars e = .ok w) :
    (word base e).eval heap = .ok w := by
  obtain ⟨_, v, result, agree⟩ := expr_sound locals bound e valid
  exact agree _ he ▸ result

theorem test_eval {heap : Heap} {base : Nat} {vars : Array (Option UInt64)} {w : UInt64}
    (locals : Locals heap base vars) (bound : base + 2 * vars.size ≤ 2^64)
    (e : Expr) (valid : e.validate vars.size = .ok ()) (he : eval vars e = .ok w) :
    (test base e).eval heap = .ok (truth (w != 0)) := by
  obtain ⟨v, r⟩ := expr_result locals bound e valid
  exact r.agree _ he ▸ eval_test r.result

theorem argsDefined_eval {heap : Heap} {base : Nat} {vars : Array (Option UInt64)}
    (locals : Locals heap base vars) (bound : base + 2 * vars.size ≤ 2^64)
    (args : List Expr) (valid : ∀ e ∈ args, e.validate vars.size = .ok ()) :
    (argsDefined base args).eval heap = .ok (truth (args.mapM (eval vars)).isOk) := by
  induction args with
  | nil => rfl
  | cons e es ih =>
    rw [argsDefined, Scalar.eval, defined_eval locals bound e (valid _ List.mem_cons_self),
      ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)), List.mapM_cons]
    simp only [bind, Except.bind, evalBin, BinOp.isShift, Bool.false_and, Bool.false_eq_true,
      ite_false, truth_and]
    cases eval vars e <;> cases es.mapM (eval vars) <;> rfl

theorem args_eval {heap : Heap} {base : Nat} {vars : Array (Option UInt64)} {words : List UInt64}
    (locals : Locals heap base vars) (bound : base + 2 * vars.size ≤ 2^64)
    (args : List Expr) (valid : ∀ e ∈ args, e.validate vars.size = .ok ())
    (he : args.mapM (eval vars) = .ok words) :
    (args.map (word base)).mapM (Scalar.eval heap) = .ok words := by
  induction args generalizing words with
  | nil => exact he
  | cons e es ih =>
    rw [List.mapM_cons] at he
    obtain ⟨v, hv, he⟩ := bind_ok he
    obtain ⟨vs, hvs, he⟩ := bind_ok he
    rw [List.map_cons, List.mapM_cons, word_eval locals bound e (valid _ List.mem_cons_self) hv,
      ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)) hvs]
    exact he

theorem args_length {vars : Array (Option UInt64)} {args : List Expr} {words : List UInt64}
    (he : args.mapM (eval vars) = .ok words) : args.length = words.length := by
  induction args generalizing words with
  | nil => cases Except.ok.inj he; rfl
  | cons e es ih =>
    rw [List.mapM_cons] at he
    obtain ⟨v, _, he⟩ := bind_ok he
    obtain ⟨vs, hvs, he⟩ := bind_ok he
    cases Except.ok.inj he
    exact congrArg Nat.succ (ih hvs)

theorem args_error_ne_fuel {vars : Array (Option UInt64)} {args : List Expr} {msg : String}
    (he : args.mapM (eval vars) = .error msg) : msg ≠ "instruction budget exhausted" := by
  induction args with
  | nil => cases he
  | cons e es ih =>
    rw [List.mapM_cons] at he
    cases hv : eval vars e with
    | error err =>
      rw [hv] at he
      cases Except.error.inj he
      exact eval_error_ne_fuel hv
    | ok v =>
      rw [hv] at he
      cases hvs : es.mapM (eval vars) with
      | error err =>
        rw [hvs] at he
        cases Except.error.inj he
        exact ih hvs
      | ok => rw [hvs] at he; cases he

theorem payload_eval {heap : Heap} {base : Nat} {vars : Array (Option UInt64)} {w : UInt64}
    (locals : Locals heap base vars) (bound : base + 2 * vars.size ≤ 2^64)
    (width : Nat) (e : Expr) (valid : e.validate vars.size = .ok ()) (he : eval vars e = .ok w) :
    (payload base width e).eval heap = .ok (mask (8 * width) w) := by
  rw [payload, Scalar.eval, word_eval locals bound e valid he, Scalar.eval]
  change Except.ok (w &&& mask 64 (mask (8 * width) (~~~0))) = _
  rw [mask64_eq]
  have all (m : UInt64) : ~~~(0 : UInt64) &&& m = m :=
    (UInt64.and_comm _ _).trans UInt64.and_neg_one
  simp only [mask, all]

end Silmaril.Proofs.Machine.BNIL.Simulation
