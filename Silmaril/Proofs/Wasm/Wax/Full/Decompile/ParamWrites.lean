module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamReify

@[expose] public section

/-! # Proofs: local writes

* `initLocals_self`: production's context update after a write to an initialized local is the
  identity (`List.set` of the existing entry).
* `checkInstr_localSet` / `checkInstr_localTee`: the exact typed stack effects. From
  `S ++ [t]`, `local.set k` pops one value, pushes nothing and records `[k]`; `local.tee k` pops
  one value, pushes `t` back and records `[k]`. Production accepts a write to an uninitialized
  local too, so these take any initialization state. Only the reification lemmas need `.set`.
* `check_write` / `fold_write`: one write on top of an operand with recorded writes.
* `reifiesS_set` and `reifiesW_tee`: a write keeps the operand's prefix in front, and converts
  to `setWax` / `teeWax` through production's one-operand cut with no folding hazard.
* `takeArgs_stmt`: a statement entry (arity 0) stops `takeArgs`.
* `check_stmts`, `fold_stmts` and `forest_seq`: statements in sequence, then a final value.
* `fold_bin_after_stmt`: a binary operator after a statement takes only the operand pushed after
  the statement and leaves one hole.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WritesP

open Silmaril.Wasm Silmaril.Wasm.Validation Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeP (padStack_zero checkInstr_binOp)
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.ReifyP

theorem initLocals_self (C : Context) (k : Nat) (t : CValType)
    (h : C.locals[k]? = some ⟨.set, t⟩) : C.initLocals [k] = C := by
  obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.1 h
  simp only [Context.initLocals, List.map, h, Option.map_some, Option.getD_some,
    Context.withLocals, Context.setLocal]
  rw [← he, List.set_getElem_self]

theorem popOk_one (Δ : TypeCtx) (S : List CValType) (nt : NumType) :
    popOk Δ (S ++ [Ty.num nt]) [Ty.num nt] = true := by
  unfold popOk
  simp only [List.length_cons, List.length_nil, List.length_append]
  cases nt <;> rename_i t <;> cases t <;> simp <;> with_unfolding_all rfl

theorem checkInstr_localSet (C : Context) (S : List CValType) (x : LocalIdx) (q : Init)
    (nt : NumType) (h : C.locals[x.toNat]? = some ⟨q, Ty.num nt⟩) :
    checkInstr atomC tyOkC C (S ++ [Ty.num nt]) (.localSet x) = some (.normal 1 [x.toNat] []) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C (S ++ [Ty.num nt]) (.localSet x) = none := rfl
  have hn : numericCheck? C (S ++ [Ty.num nt]) (.localSet x) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, hn, variableCheck?, variableType?, h,
    Option.bind_some, finishCheck, popOk_one]
  rfl

theorem checkInstr_localTee (C : Context) (S : List CValType) (x : LocalIdx) (q : Init)
    (nt : NumType) (h : C.locals[x.toNat]? = some ⟨q, Ty.num nt⟩) :
    checkInstr atomC tyOkC C (S ++ [Ty.num nt]) (.localTee x) =
      some (.normal 1 [x.toNat] [Ty.num nt]) := by
  have hp : parametricCheck? (@tyOkC C.toTypeCtx) C (S ++ [Ty.num nt]) (.localTee x) = none := rfl
  have hn : numericCheck? C (S ++ [Ty.num nt]) (.localTee x) = none := rfl
  simp only [checkInstr, directStep, atomC, atomicA?, hp, hn, variableCheck?, variableType?, h,
    Option.bind_some, finishCheck, popOk_one]
  rfl

theorem withWrites_nil (r : Option (List CValType × List Nat × Nat)) : withWrites [] r = r := by
  cases r <;> rfl

theorem withWrites_append (a b : List Nat) (r : Option (List CValType × List Nat × Nat)) :
    withWrites a (withWrites b r) = withWrites (a ++ b) r := by
  cases r <;> simp [withWrites]

theorem reifiesW_of_reifiesP {C : Context} {code : List Instr} {nt : NumType} {x : Fold.Term}
    {pre : List (Wax.Full.Instr Wax.Full.Loc)} {w : Wax.Full.Instr Wax.Full.Loc}
    (h : ReifiesP C code nt x pre w) : ReifiesW C code nt [] x pre w :=
  ⟨fun S g rest => by rw [withWrites_nil]; exact h.check S g rest, h.fold, h.conv, h.noParams⟩

/-- The validation step of a one-operand write `h`, from operand-with-writes `ca`. -/
theorem check_write {C : Context} {ca : List Instr} {na : NumType} {ws : List Nat} {h : Instr}
    {k : Nat} {out : List CValType}
    (hca : ∀ S g rest, checkSeq atomC tyOkC C S false g (ca ++ rest) =
      withWrites ws (checkSeq atomC tyOkC C (S ++ [Ty.num na]) false g rest))
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [Ty.num na]) h = some (.normal 1 [k] out))
    (hres : resOk tyOkC C.toTypeCtx out = true) (hk : (C.locals[k]?).isSome = true)
    (hC : C.initLocals [k] = C) (S : List CValType) (g : Option (List CValType))
    (rest : List Instr) :
    checkSeq atomC tyOkC C S false g ((ca ++ [h]) ++ rest) =
      withWrites (ws ++ [k]) (checkSeq atomC tyOkC C (S ++ out) false g rest) := by
  rw [List.append_assoc, hca, ← withWrites_append]
  congr 1
  simp only [List.singleton_append, checkSeq, padFor, Bool.false_eq_true, ↓reduceIte,
    padStack_zero]
  rw [hci S]
  simp only [localsOk, List.all_cons, List.all_nil, hk, hres, Bool.and_self, ↓reduceIte,
    List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel, List.take_left',
    hC]
  rw [show 1 - (S.length + (0 + 1)) = 0 by omega]
  cases checkSeq atomC tyOkC C (S ++ out) false g rest with
  | none => rfl
  | some r => obtain ⟨a, b, c⟩ := r; simp [withWrites]

theorem fold_write {C : Context} {ca : List Instr} {na : NumType} {h : Instr} {k : Nat}
    {out : List CValType} {xa : Fold.Term}
    (hca : ∀ S stk rest, Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk (ca ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num na], false⟩ ((xa, 1) :: stk) rest)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [Ty.num na]) h = some (.normal 1 [k] out))
    (hb : ∀ s, Fold.foldBodies Stack.oracle s h = [])
    (hC : C.initLocals [k] = C) (S : List CValType) (stk : List Fold.Entry) (rest : List Instr) :
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk ((ca ++ [h]) ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ out, false⟩
        ((.node (Fold.head h) 0 [xa] [], out.length) :: stk) rest := by
  rw [List.append_assoc, hca]
  have hc := hci S
  simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
    Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, List.length_append, List.length_cons,
    List.length_nil, Nat.add_sub_cancel, List.take_left', hC]
  simp only [Stack.oracle] at hb
  simp only [Fold.push, hb]
  rfl

theorem reifiesS_set {C : Context} {ca : List Instr} {nt : NumType} {ws : List Nat}
    {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)} {wa : Wax.Full.Instr Wax.Full.Loc}
    (x : LocalIdx) (h : C.locals[x.toNat]? = some ⟨.set, Ty.num nt⟩)
    (ha : ReifiesW C ca nt ws xa pa wa) :
    ReifiesS C (ca ++ [.localSet x]) (ws ++ [x.toNat])
      (.node (Fold.head (.localSet x)) 0 [xa] []) pa (setWax x.toNat wa) where
  check S g rest := by
    have := check_write ha.check (checkInstr_localSet C · x _ nt h) rfl (by simp [h])
      (initLocals_self C _ _ h) S g rest
    simpa using this
  fold S stk rest := by
    have := fold_write ha.fold (checkInstr_localSet C · x _ nt h) (fun _ => rfl)
      (initLocals_self C _ _ h) S stk rest
    simpa using this
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble1 tys' d (Fold.head (.localSet x)) (setWax x.toNat) rfl rfl
      (fun _ => rfl) pa wa ha.noParams

theorem reifiesW_tee {C : Context} {ca : List Instr} {nt : NumType} {ws : List Nat}
    {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)} {wa : Wax.Full.Instr Wax.Full.Loc}
    (x : LocalIdx) (h : C.locals[x.toNat]? = some ⟨.set, Ty.num nt⟩)
    (ha : ReifiesW C ca nt ws xa pa wa) :
    ReifiesW C (ca ++ [.localTee x]) nt (ws ++ [x.toNat])
      (.node (Fold.head (.localTee x)) 0 [xa] []) pa (teeWax x.toNat wa) where
  check := check_write ha.check (checkInstr_localTee C · x _ nt h) (resOk_num _ nt) (by simp [h])
      (initLocals_self C _ _ h)
  fold := fold_write ha.fold (checkInstr_localTee C · x _ nt h) (fun _ => rfl)
      (initLocals_self C _ _ h)
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble1 tys' d (Fold.head (.localTee x)) (teeWax x.toNat) rfl rfl
      (fun _ => rfl) pa wa ha.noParams
  noParams := rfl

/-- **Ordering.** A later instruction never takes a statement entry as an operand. -/
theorem takeArgs_stmt (n : Nat) (x : Fold.Term) (stk : List Fold.Entry) :
    Fold.takeArgs n ((x, 0) :: stk) = ([], (x, 0) :: stk) := by
  cases n <;> simp [Fold.takeArgs]

theorem check_stmts {C : Context} : ∀ (ss : List (ReifiedS C)) (S : List CValType)
    (g : Option (List CValType)) (rest : List Instr),
    checkSeq atomC tyOkC C S false g ((ss.flatMap (·.code)) ++ rest) =
      withWrites (ss.flatMap (·.ws)) (checkSeq atomC tyOkC C S false g rest)
  | [], S, g, rest => (withWrites_nil _).symm
  | s :: ss, S, g, rest => by
    rw [List.flatMap_cons, List.append_assoc, s.ok.check, check_stmts ss, withWrites_append,
      List.flatMap_cons]

theorem fold_stmts {C : Context} : ∀ (ss : List (ReifiedS C)) (S : List CValType)
    (stk : List Fold.Entry) (rest : List Instr),
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk ((ss.flatMap (·.code)) ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S, false⟩ ((ss.map fun s => (s.term, 0)).reverse ++ stk) rest
  | [], S, stk, rest => rfl
  | s :: ss, S, stk, rest => by
    rw [List.flatMap_cons, List.append_assoc, s.ok.fold, fold_stmts ss]
    simp

/-- **Statement sequencing.** Statements `ss` then a final value `e`: validation records the
writes in order, the fold leaves one entry per statement then the value, and the forest converts
to each statement's prefix and statement in order, then the value's prefix and expression. -/
theorem forest_seq {C : Context} (ss : List (ReifiedS C)) {ce : List Instr} {nt : NumType}
    {we : List Nat} {xe : Fold.Term} {pe : List (Wax.Full.Instr Wax.Full.Loc)}
    {e : Wax.Full.Instr Wax.Full.Loc} (he : ReifiesW C ce nt we xe pe e) :
    (∀ (S : List CValType) (g : Option (List CValType)) (rest : List Instr),
      checkSeq atomC tyOkC C S false g (ss.flatMap (·.code) ++ ce ++ rest) =
        withWrites (ss.flatMap (·.ws) ++ we) (checkSeq atomC tyOkC C (S ++ [Ty.num nt]) false g rest)) ∧
    Fold.foldSeq Stack.oracle ⟨C, [], false⟩ [] (ss.flatMap (·.code) ++ ce) =
      (xe, 1) :: (ss.map fun s => (s.term, 0)).reverse ∧
    Fold.forest ((xe, 1) :: (ss.map fun s => (s.term, 0)).reverse) = ss.map (·.term) ++ [xe] ∧
    (∀ (tys' : List Silmaril.Wasm.SubType) (d : Nat),
      Convert.forest tys' d (ss.map (·.term) ++ [xe]) =
        .ok (ss.flatMap (fun s => s.pre ++ [s.wax]) ++ pe ++ [e], [])) := by
  refine ⟨fun S g rest => ?_, ?_, ?_, fun tys' d => ?_⟩
  · rw [List.append_assoc, check_stmts, he.check, withWrites_append]
  · have := fold_stmts ss [] [] ce
    rw [List.append_nil] at this
    rw [this, ← List.append_nil ce, he.fold]
    rfl
  · simp [Fold.forest, Function.comp_def]
  · have ht : ∀ ss : List (ReifiedS C), Convert.terms tys' d (ss.map (·.term) ++ [xe]) =
        .ok (ss.map (fun s => (s.pre, s.wax, [])) ++ [(pe, e, [])]) := by
      intro ss
      induction ss with
      | nil =>
        simp only [List.map_nil, List.nil_append, Convert.terms, he.conv]
        rfl
      | cons s ss ih =>
        simp only [List.map_cons, List.cons_append, Convert.terms, s.ok.conv, ih]
        rfl
    simp only [Convert.forest, ht]
    simp [bind, Except.bind, pure, Except.pure, List.flatMap_map]

/-- **Ordering through a binary operator.** After an operand `xa`, a statement `xs` and an
operand `xb`, an integer binary operator takes `xb` only. The statement and everything before it
stay in place, and the operator gets one hole. -/
theorem fold_bin_after_stmt (C : Context) (S : List CValType) (t : IntType) (o : IntBinOp)
    (xs xb : Fold.Term) (stk : List Fold.Entry) (rest : List Instr) :
    Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num (.int t), Ty.num (.int t)], false⟩
        ((xb, 1) :: (xs, 0) :: stk) (.intBinOp t o :: rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ [Ty.num (.int t)], false⟩
        ((.node (Fold.head (.intBinOp t o)) 1 [xb] [], 1) :: (xs, 0) :: stk) rest := by
  have hc := checkInstr_binOp C S t o
  simp only [Fold.foldSeq, Stack.oracle, Stack.step, padFor, Bool.false_eq_true, ↓reduceIte,
    padStack_zero, hc, List.length_append, List.length_cons, List.length_nil]
  rw [show C.initLocals [] = C from rfl,
    show S.length + (0 + 1 + 1) - 2 = S.length by omega, List.take_left' rfl]
  simp only [Fold.push, Fold.takeArgs, ↓reduceIte]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WritesP
