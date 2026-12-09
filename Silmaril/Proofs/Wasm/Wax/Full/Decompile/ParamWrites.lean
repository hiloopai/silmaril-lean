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
* `step_pop` and the `reifiesW_*` combinators: every operand combinator of `ReifyP`, with
  recorded writes. Validation appends the operands' writes in operand order. The fold and
  conversion are production's, unchanged. A block or `if` body's writes are dropped outward, as
  production `checkInstr` reports `[]` for the structured instruction after `localsOk` on the
  body's writes.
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

/-! ## Operand combinators with recorded writes -/

/-- One validator step of an instruction that pops `ins` and pushes one numeric result, recording
no writes. -/
theorem step_pop {C : Context} {S ins : List CValType} {h : Instr} {tr : NumType}
    (hci : checkInstr atomC tyOkC C (S ++ ins) h = some (.normal ins.length [] [Ty.num tr]))
    (g : Option (List CValType)) (rest : List Instr) :
    checkSeq atomC tyOkC C (S ++ ins) false g (h :: rest) =
      checkSeq atomC tyOkC C (S ++ [Ty.num tr]) false g rest := by
  simp only [checkSeq, padFor, Bool.false_eq_true, ↓reduceIte, padStack_zero, hci,
    localsOk_nil, resOk_num, Bool.and_self, List.length_append, Nat.add_sub_cancel,
    List.take_left', show C.initLocals [] = C from rfl, List.nil_append]
  rw [show ins.length - (S.length + ins.length) = 0 by omega]
  cases checkSeq atomC tyOkC C (S ++ [Ty.num tr]) false g rest <;> rfl

theorem reifiesW_two {C : Context} {ca cb : List Instr} {na nb tr : NumType} {h : Instr}
    {wsa wsb : List Nat} {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb : Wax.Full.Instr Wax.Full.Loc}
    {f : Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesW C ca na wsa xa pa wa) (hb : ReifiesW C cb nb wsb xb pb wb)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [Ty.num na, Ty.num nb]) h =
      some (.normal 2 [] [Ty.num tr]))
    (hbod : ∀ s, Fold.foldBodies Stack.oracle s h = [])
    (hcap : Convert.capacity (Fold.head h) 2 = 2)
    (hhaz : Convert.needsUnfoldable (Fold.head h) = false)
    (hnode : ∀ tys' d a b, Convert.node tys' d (Fold.head h) [a, b] [] = .ok (f a b, []))
    (hnp : ∀ a b, Convert.hasParams (f a b) = false) :
    ReifiesW C (ca ++ cb ++ [h]) tr (wsa ++ wsb) (.node (Fold.head h) 0 [xa, xb] [])
      (binPre pa wa pb) (f (binArg wa pb) wb) where
  check S g rest := by
    simp only [List.append_assoc]
    rw [ha.check, hb.check, withWrites_append, List.singleton_append, List.append_assoc,
      List.singleton_append, step_pop (hci S)]
  fold := fold2 ha.fold hb.fold hci hbod
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv, hb.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble2 tys' d (Fold.head h) f hcap hhaz (hnode tys' d) pa pb wa wb ha.noParams
      hb.noParams
  noParams := hnp _ _

theorem reifiesW_hazard {C : Context} {ca : List Instr} {na tr : NumType} {h : Instr}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa : Wax.Full.Instr Wax.Full.Loc}
    {f : Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesW C ca na ws xa pa wa)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [Ty.num na]) h = some (.normal 1 [] [Ty.num tr]))
    (hbod : ∀ s, Fold.foldBodies Stack.oracle s h = [])
    (hcap : Convert.capacity (Fold.head h) 1 = 1)
    (hhaz : Convert.needsUnfoldable (Fold.head h) = true)
    (hnode : ∀ tys' d a, Convert.node tys' d (Fold.head h) [a] [] = .ok (f a, []))
    (hnp : ∀ a, Convert.hasParams (f a) = false) :
    ReifiesW C (ca ++ [h]) tr ws (.node (Fold.head h) 0 [xa] []) (unPre pa wa) (f (unArg wa)) where
  check S g rest := by
    rw [List.append_assoc, ha.check, List.singleton_append, step_pop (hci S)]
  fold := fold1 ha.fold hci hbod
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble1_hazard tys' d (Fold.head h) f hcap hhaz (hnode tys' d) pa wa ha.noParams
  noParams := hnp _

theorem reifiesW_one {C : Context} {ca : List Instr} {na tr : NumType} {h : Instr}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa : Wax.Full.Instr Wax.Full.Loc}
    {f : Wax.Full.Instr Wax.Full.Loc → Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesW C ca na ws xa pa wa)
    (hci : ∀ S, checkInstr atomC tyOkC C (S ++ [Ty.num na]) h = some (.normal 1 [] [Ty.num tr]))
    (hbod : ∀ s, Fold.foldBodies Stack.oracle s h = [])
    (hcap : Convert.capacity (Fold.head h) 1 = 1)
    (hhaz : Convert.needsUnfoldable (Fold.head h) = false)
    (hnode : ∀ tys' d a, Convert.node tys' d (Fold.head h) [a] [] = .ok (f a, []))
    (hnp : ∀ a, Convert.hasParams (f a) = false) :
    ReifiesW C (ca ++ [h]) tr ws (.node (Fold.head h) 0 [xa] []) pa (f wa) where
  check S g rest := by
    rw [List.append_assoc, ha.check, List.singleton_append, step_pop (hci S)]
  fold := fold1 ha.fold hci hbod
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble1 tys' d (Fold.head h) f hcap hhaz (hnode tys' d) pa wa ha.noParams
  noParams := hnp _

theorem reifiesW_bin {C : Context} {t : IntType} (o : IntBinOp) {ca cb : List Instr}
    {wsa wsb : List Nat} {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesW C ca (.int t) wsa xa pa wa) (hb : ReifiesW C cb (.int t) wsb xb pb wb) :
    ReifiesW C (ca ++ cb ++ [.intBinOp t o]) (.int t) (wsa ++ wsb)
      (.node (Fold.head (.intBinOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (binBody o (binArg wa pb) wb) :=
  reifiesW_two ha hb (checkInstr_binOp C · t o) (fun _ => rfl) rfl rfl
    (fun _ _ a b => by cases o <;> rfl) (fun _ _ => by cases o <;> rfl)

theorem reifiesW_fbin {C : Context} {t : FloatType} (o : FloatBinOp) {ca cb : List Instr}
    {wsa wsb : List Nat} {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesW C ca (.float t) wsa xa pa wa) (hb : ReifiesW C cb (.float t) wsb xb pb wb) :
    ReifiesW C (ca ++ cb ++ [.floatBinOp t o]) (.float t) (wsa ++ wsb)
      (.node (Fold.head (.floatBinOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (fbinWax o (binArg wa pb) wb) :=
  reifiesW_two ha hb (checkInstr_fbinOp C · t o) (fun _ => rfl) rfl rfl
    (fun _ _ a b => by cases o <;> rfl) (fun _ _ => by cases o <;> rfl)

theorem reifiesW_fcmp {C : Context} {t : FloatType} (o : FloatRelOp) {ca cb : List Instr}
    {wsa wsb : List Nat} {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesW C ca (.float t) wsa xa pa wa) (hb : ReifiesW C cb (.float t) wsb xb pb wb) :
    ReifiesW C (ca ++ cb ++ [.floatRelOp t o]) (.int .i32) (wsa ++ wsb)
      (.node (Fold.head (.floatRelOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (fcmpWax o (binArg wa pb) wb) :=
  reifiesW_two ha hb (checkInstr_frelOp C · t o) (fun _ => rfl) rfl rfl
    (fun _ _ a b => by simp only [Convert.node, fcmpWax, fcmpOp_eq]; rfl) (fun _ _ => rfl)

theorem reifiesW_icmp {C : Context} {t : IntType} (o : IntRelOp) {ca cb : List Instr}
    {wsa wsb : List Nat} {xa xb : Fold.Term} {pa pb : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesW C ca (.int t) wsa xa pa wa) (hb : ReifiesW C cb (.int t) wsb xb pb wb) :
    ReifiesW C (ca ++ cb ++ [.intRelOp t o]) (.int .i32) (wsa ++ wsb)
      (.node (Fold.head (.intRelOp t o)) 0 [xa, xb] []) (binPre pa wa pb)
      (icmpWax o (binArg wa pb) wb) :=
  reifiesW_two ha hb (checkInstr_irelOp C · t o) (fun _ => rfl) rfl rfl
    (fun _ _ a b => by simp only [Convert.node, icmpWax, icmpOp_eq]; rfl) (fun _ _ => rfl)

theorem reifiesW_funop {C : Context} {t : FloatType} (o : FloatUnOp) {ca : List Instr}
    {ws : List Nat} {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa : Wax.Full.Instr Wax.Full.Loc} (ha : ReifiesW C ca (.float t) ws xa pa wa) :
    ReifiesW C (ca ++ [.floatUnOp t o]) (.float t) ws
      (.node (Fold.head (.floatUnOp t o)) 0 [xa] []) (unPre pa wa) (funopWax o (unArg wa)) :=
  reifiesW_hazard ha (checkInstr_funOp C · t o) (fun _ => rfl) rfl rfl
    (fun tys' d a => node_funop tys' d t o a) (fun _ => by cases o <;> rfl)

theorem reifiesW_eqz {C : Context} {t : IntType} {ca : List Instr} {ws : List Nat}
    {xa : Fold.Term} {pa : List (Wax.Full.Instr Wax.Full.Loc)} {wa : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesW C ca (.int t) ws xa pa wa) :
    ReifiesW C (ca ++ [.intTestOp t .eqz]) (.int .i32) ws
      (.node (Fold.head (.intTestOp t .eqz)) 0 [xa] []) pa (eqzWax wa) :=
  reifiesW_one ha (checkInstr_eqz C · t) (fun _ => rfl) rfl rfl (fun _ _ _ => rfl) (fun _ => rfl)

theorem reifiesW_select {C : Context} {nt : NumType} {ca cb cc : List Instr}
    {wsa wsb wsc : List Nat} {xa xb xc : Fold.Term} {pa pb pc : List (Wax.Full.Instr Wax.Full.Loc)}
    {wa wb wc : Wax.Full.Instr Wax.Full.Loc}
    (ha : ReifiesW C ca nt wsa xa pa wa) (hb : ReifiesW C cb nt wsb xb pb wb)
    (hc : ReifiesW C cc (.int .i32) wsc xc pc wc) :
    ReifiesW C (ca ++ cb ++ cc ++ [.select none]) nt (wsa ++ wsb ++ wsc)
      (.node (Fold.head (.select none)) 0 [xa, xb, xc] [])
      (cutPre false [(pa, wa, []), (pb, wb, []), (pc, wc, [])])
      (selectWax ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 2 Convert.hole)
        ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 0 Convert.hole)
        ((cutOps false [(pa, wa, []), (pb, wb, []), (pc, wc, [])]).getD 1 Convert.hole)) where
  check S g rest := by
    simp only [List.append_assoc]
    rw [ha.check, hb.check, hc.check, withWrites_append, withWrites_append]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [step_pop (checkInstr_select C S nt)]
  fold S stk rest := by
    simp only [List.append_assoc]
    rw [ha.fold, hb.fold, hc.fold]
    have hi := checkInstr_select C S nt
    simp only [Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, List.append_assoc, List.cons_append,
      List.nil_append, hi]
    have hs : List.take ((S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]).length - 3)
        (S ++ [Ty.num nt, Ty.num nt, Ty.num (.int .i32)]) = S := by simp
    simp only [List.length_cons, List.length_nil, hs, show C.initLocals [] = C from rfl]
    rfl
  conv tys' d := by
    simp only [Convert.term, Convert.terms, Convert.forests, ha.conv, hb.conv, hc.conv]
    simp only [bind, Except.bind, pure, Except.pure]
    exact assemble_cut tys' d (Fold.head (.select none)) [(pa, wa, []), (pb, wb, []), (pc, wc, [])]
      rfl (by simp [ha.noParams, hb.noParams, hc.noParams]) (by simp) rfl
  noParams := rfl

theorem check_argsW (C : Context) : ∀ (as : List (ReifiedW C)) (S : List CValType)
    (g : Option (List CValType)) (rest : List Instr),
    checkSeq atomC tyOkC C S false g (as.flatMap (·.code) ++ rest) =
      withWrites (as.flatMap (·.ws))
        (checkSeq atomC tyOkC C (S ++ as.map (fun a => Ty.num a.nt)) false g rest)
  | [], S, g, rest => by simp [withWrites_nil]
  | a :: as, S, g, rest => by
    rw [List.flatMap_cons, List.append_assoc, a.ok.check, check_argsW C as, withWrites_append]
    simp

theorem fold_argsW (C : Context) : ∀ (as : List (ReifiedW C)) (S : List CValType)
    (stk : List Fold.Entry) (rest : List Instr),
    Fold.foldSeq Stack.oracle ⟨C, S, false⟩ stk (as.flatMap (·.code) ++ rest) =
      Fold.foldSeq Stack.oracle ⟨C, S ++ as.map (fun a => Ty.num a.nt), false⟩
        ((as.map (·.term)).reverse.map (·, 1) ++ stk) rest
  | [], S, stk, rest => by simp
  | a :: as, S, stk, rest => by
    rw [List.flatMap_cons, List.append_assoc, a.ok.fold, fold_argsW C as]
    simp

theorem terms_argsW {C : Context} (tys' : List Silmaril.Wasm.SubType) (d : Nat) :
    ∀ as : List (ReifiedW C),
      Convert.terms tys' d (as.map (·.term)) = .ok (ReifiedW.convs as)
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, Convert.terms, a.ok.conv, terms_argsW tys' d as]
    rfl

theorem reifiesW_call (C : Context) (f : FuncIdx) (d : DefType) (ps rs : Ty (.list .val))
    (rt : NumType) (hf : C.funcs[f.toNat]? = some d) (hd : funcOfDef? d = some (ps, rs))
    (as : List (ReifiedW C)) (hps : ps.toList = as.map fun a => Ty.num a.nt)
    (hrs : rs.toList = [Ty.num rt]) :
    ReifiesW C (as.flatMap (·.code) ++ [.call f]) rt (as.flatMap (·.ws))
      (.node (Fold.head (.call f)) 0 (as.map (·.term)) [])
      (cutPre false (ReifiedW.convs as))
      (Convert.mk (.call (Convert.mk (.get (Convert.ident (Convert.funcName f.toNat))))
        (cutOps false (ReifiedW.convs as)))) where
  check S g rest := by
    have hps' : ps.toList = (as.map (·.nt)).map (Ty.num ·) := by rw [hps, List.map_map]; rfl
    have htys : as.map (fun a => Ty.num a.nt) = (as.map (·.nt)).map (Ty.num ·) := by
      simp [List.map_map]
    rw [List.append_assoc, check_argsW, htys, List.singleton_append,
      check_call C S f d ps rs _ rt hf hd hps' hrs]
  fold S stk rest := by
    have hps' : ps.toList = (as.map (·.nt)).map (Ty.num ·) := by rw [hps, List.map_map]; rfl
    have htys : as.map (fun a => Ty.num a.nt) = (as.map (·.nt)).map (Ty.num ·) := by
      simp [List.map_map]
    rw [List.append_assoc, fold_argsW, htys, List.singleton_append,
      fold_call C S f d ps rs _ rt hf hd hps' hrs (as.map (·.term)) (by simp) stk rest]
  conv tys' d' := by
    simp only [Convert.term, terms_argsW, Convert.forests, bind, Except.bind, pure, Except.pure]
    exact assemble_cut tys' d' (Fold.head (.call f)) (ReifiedW.convs as)
      (by simp [ReifiedW.convs]; rfl) (by simp [ReifiedW.convs]; exact fun a _ => a.ok.noParams)
      (by simp [ReifiedW.convs]) rfl
  noParams := rfl

theorem body_checkW {C : Context} {code : List Instr} {t : NumType} {ws : List Nat}
    {x : Fold.Term} {pre : List (Wax.Full.Instr Wax.Full.Loc)} {w : Wax.Full.Instr Wax.Full.Loc}
    (h : ReifiesW C code t ws x pre w) :
    checkSeq atomC tyOkC C [] false (some [Ty.num t]) code = some ([Ty.num t], ws, 0) := by
  have hc := h.check [] (some [Ty.num t]) []
  rw [List.append_nil] at hc
  rw [hc]
  simp only [List.nil_append, checkSeq, endPad, Bool.false_eq_true, ↓reduceIte,
    List.replicate_zero, resOk_num, Bool.and_true]
  have hs : resSub C.toTypeCtx [Ty.num t] [Ty.num t] = true := resSub_num _ [t]
  simp [hs, withWrites]

theorem checkInstr_blockW (C : Context) (S : List CValType) {code : List Instr} {t : NumType}
    {ws : List Nat} {x : Fold.Term} {pre : List (Wax.Full.Instr Wax.Full.Loc)}
    {w : Wax.Full.Instr Wax.Full.Loc}
    (h : ReifiesW (C.withLabel [Ty.num t]) code t ws x pre w) (hws : localsOk C ws = true) :
    checkInstr atomC tyOkC C S (.block (.value (.num t)) code) = some (.normal 0 [] [Ty.num t]) := by
  have hr : resOk tyOkC C.toTypeCtx [] = true := rfl
  simp only [checkInstr, blockType_num, hr, resOk_num, Bool.and_self, ↓reduceIte, body_checkW h,
    hws, stepA]
  have : topSub C.toTypeCtx S [] = true := by
    simp [topSub, resSub]; with_unfolding_all rfl
  simp [this]

theorem checkInstr_ifW (C : Context) (S : List CValType) {ct ce : List Instr} {t : NumType}
    {wst wse : List Nat} {xt xe : Fold.Term} {pt pe : List (Wax.Full.Instr Wax.Full.Loc)}
    {wt we : Wax.Full.Instr Wax.Full.Loc}
    (ht : ReifiesW (C.withLabel [Ty.num t]) ct t wst xt pt wt)
    (he : ReifiesW (C.withLabel [Ty.num t]) ce t wse xe pe we)
    (hwt : localsOk C wst = true) (hwe : localsOk C wse = true) :
    checkInstr atomC tyOkC C (S ++ [Ty.num (.int .i32)]) (.if_ (.value (.num t)) ct ce) =
      some (.normal 1 [] [Ty.num t]) := by
  have hr : resOk tyOkC C.toTypeCtx [] = true := rfl
  simp only [checkInstr, blockType_num, hr, resOk_num, Bool.and_self, ↓reduceIte, body_checkW ht,
    body_checkW he, hwt, hwe, stepA, List.nil_append]
  have h' : topSub C.toTypeCtx (S ++ [Ty.num (.int .i32)]) [Ty.i32] = true :=
    topSub_num C.toTypeCtx S [.int .i32]
  simp [h']

theorem reifiesW_block {C : Context} {code : List Instr} {t : NumType} {ws : List Nat}
    {x : Fold.Term} {pre : List (Wax.Full.Instr Wax.Full.Loc)} {w : Wax.Full.Instr Wax.Full.Loc}
    (h : ReifiesW (C.withLabel [Ty.num t]) code t ws x pre w) (hws : localsOk C ws = true) :
    ReifiesW C [.block (.value (.num t)) code] t []
      (.node (Fold.head (.block (.value (.num t)) code)) 0 [] [[x]]) []
      (Convert.mk (.block none ⟨[], [Convert.numType t]⟩ (Convert.L (pre ++ [w])))) where
  check S g rest := by
    rw [withWrites_nil, List.singleton_append, ← List.append_nil S, step_pop (S := S) (ins := [])
      (by simpa using checkInstr_blockW C S h hws), List.append_nil]
  fold S stk rest := by
    have hc := checkInstr_blockW C S h hws
    have hb : Fold.foldSeq Stack.oracle ⟨C.withLabel [Ty.num t], [], false⟩ [] code = [(x, 1)] := by
      have := h.fold [] [] []
      rw [List.append_nil] at this
      rw [this]; rfl
    simp only [Stack.oracle] at hb
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hc, Nat.sub_zero, List.take_length,
      show C.initLocals [] = C from rfl, Fold.foldBodies, Stack.body, blockType_num, hb]
    rfl
  conv tys' d := by
    have hh : Fold.head (.block (.value (.num t)) code) = .block (.value (.num t)) [] := rfl
    simp only [Convert.term, Convert.terms, Convert.forests, h.conv, hh]
    simp [bind, Except.bind, pure, Except.pure, Convert.assemble, Convert.capacity,
      Convert.needsUnfoldable, Convert.node, Convert.blockType, Convert.valType, Convert.labelIf]
  noParams := rfl

theorem reifiesW_if {C : Context} {cc ct ce : List Instr} {t : NumType} {wsc wst wse : List Nat}
    {xc xt xe : Fold.Term}
    {pc pt pe : List (Wax.Full.Instr Wax.Full.Loc)} {wc wt we : Wax.Full.Instr Wax.Full.Loc}
    (hc : ReifiesW C cc (.int .i32) wsc xc pc wc)
    (ht : ReifiesW (C.withLabel [Ty.num t]) ct t wst xt pt wt)
    (he : ReifiesW (C.withLabel [Ty.num t]) ce t wse xe pe we)
    (hwt : localsOk C wst = true) (hwe : localsOk C wse = true) :
    ReifiesW C (cc ++ [.if_ (.value (.num t)) ct ce]) t wsc
      (.node (Fold.head (.if_ (.value (.num t)) ct ce)) 0 [xc] [[xt], [xe]]) pc
      (Convert.mk (.if_ none ⟨[], [Convert.numType t]⟩ wc (Convert.L (pt ++ [wt]))
        (some (Convert.L (pe ++ [we]))))) where
  check S g rest := by
    rw [List.append_assoc, hc.check, List.singleton_append,
      step_pop (checkInstr_ifW C S ht he hwt hwe)]
  fold S stk rest := by
    rw [List.append_assoc, hc.fold]
    have hi := checkInstr_ifW C S ht he hwt hwe
    have hbt : Fold.foldSeq Stack.oracle ⟨C.withLabel [Ty.num t], [], false⟩ [] ct = [(xt, 1)] := by
      have := ht.fold [] [] []
      rw [List.append_nil] at this
      rw [this]; rfl
    have hbe : Fold.foldSeq Stack.oracle ⟨C.withLabel [Ty.num t], [], false⟩ [] ce = [(xe, 1)] := by
      have := he.fold [] [] []
      rw [List.append_nil] at this
      rw [this]; rfl
    simp only [Stack.oracle] at hbt hbe
    simp only [List.singleton_append, Fold.foldSeq, Stack.oracle, Stack.step, padFor,
      Bool.false_eq_true, ↓reduceIte, padStack_zero, hi, List.length_append, List.length_cons,
      List.length_nil, Nat.add_sub_cancel, List.take_left', show C.initLocals [] = C from rfl,
      Fold.foldBodies, Stack.body, blockType_num, hbt, hbe]
    rfl
  conv tys' d := by
    have hh : Fold.head (.if_ (.value (.num t)) ct ce) = .if_ (.value (.num t)) [] [] := rfl
    simp only [Convert.term, Convert.terms, Convert.forests, hc.conv, ht.conv, he.conv, hh]
    cases pc <;> simp [bind, Except.bind, pure, Except.pure, Convert.assemble, Convert.capacity,
      Convert.needsUnfoldable, hc.noParams, List.zipIdx, Convert.node, Convert.blockType,
      Convert.valType, Convert.labelIf]
  noParams := rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.WritesP
