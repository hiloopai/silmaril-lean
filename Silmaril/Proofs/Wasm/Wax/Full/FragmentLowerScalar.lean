module

public import Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Defs

/-! # Proofs: lowering commutation on the scalar subprofile

See `Silmaril.Wasm.Wax.Full.Fragment.LowerScalar.Thms` for the statements.
* The instruction tables are compared case by case: every operator, cast target and scalar
  type, closed by evaluation.
* The fragment dispatcher (`Elab.value`) and the full one (`Lower.lowerAt`) are each shown to
  produce the specified code (`scalarCode`), by induction on fuel.
-/

set_option linter.unusedSimpArgs false

public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Proofs

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Fragment

/-! ## Instruction tables -/

theorem binop_commutes (renv : Resolve.Env) (ls : Resolve.Labels) (o : Wax.Binop) (k : Scalar)
    (env : Wax.Elab.Env) (st : Wax.Elab.St) :
    runFrag (Wax.Elab.binopCode o k.core) env st =
      (fullBinopCore renv ls (embedBinop o) k).map (fun w => ([w], st)) := by
  rcases o with _ | _ | _ | (_ | (_ | _)) | (_ | _) | _ | _ | _ | _ | (_ | _) | _ | _ |
    (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) <;> cases k <;> rfl

theorem plainCast_commutes (renv : Resolve.Env) (ls : Resolve.Labels) (a b : Scalar)
    (env : Wax.Elab.Env) (st : Wax.Elab.St) :
    runFrag (Wax.Elab.plainCastCode a.core b.core) env st =
      (fullCastCore renv ls (.valtype b.full) a b).map (·, st) := by
  cases a <;> cases b <;> rfl

theorem signedCast_commutes (renv : Resolve.Env) (ls : Resolve.Labels) (a : Scalar) (k : Wax.NumKind)
    (s : Wax.Signage) (strict : Bool) (env : Wax.Elab.Env) (st : Wax.Elab.St) :
    runFrag (Wax.Elab.signedCastCode a.core k s strict) env st =
      (fullCastCore renv ls (.signedtype (embedNumKind k) (embedSignage s) strict) a
        (Scalar.ofNumKind k)).map (·, st) := by
  cases a <;> cases k <;> cases s <;> cases strict <;> rfl

theorem valType_commutes (remap : String → String) (renv : Resolve.Env) (k : Scalar)
    (env : Wax.Elab.Env) (st : Wax.Elab.St) :
    runFrag (Wax.Elab.valType k.wax) env st = (fullValTypeCore remap renv k).map (·, st) := by
  cases k <;> rfl

theorem fullBinop_spec (renv : Resolve.Env) (ls : Resolve.Labels) (o : Wax.Binop) (k : Scalar) :
    fullBinopCore renv ls (embedBinop o) k = specBinop o k := by
  rcases o with _ | _ | _ | (_ | (_ | _)) | (_ | _) | _ | _ | _ | _ | (_ | _) | _ | _ |
    (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) <;> cases k <;> rfl

/-! ## The fragment dispatcher -/

theorem flexible_false {Γ : ScalarLocals} : ∀ {e : Wax.Instr} {c k}, scalarCode Γ e = some (c, k) →
    Wax.Elab.flexible e = false := by
  intro e c k h
  match e with
  | .get x => rfl
  | .binop o a b =>
    simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ca, ka⟩, ha, _⟩ := h
    simp [Wax.Elab.flexible, flexible_false ha]
  | .unop .neg a =>
    simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨ca, ka⟩, ha, _⟩ := h
    simp [Wax.Elab.flexible, flexible_false ha]
  | .unop .not a => rfl
  | .unop .pos a => simp [scalarCode] at h
  | .int _ | .float _ | .char _ | .block .. | .loop .. | .while_ .. | .if_ .. | .unreachable
  | .nop | .hole | .null | .set .. | .tee .. | .call .. | .tailCall .. | .string .. | .cast ..
  | .test .. | .nonNull _ | .struct .. | .structDefault _ | .structGet .. | .structSet ..
  | .array .. | .arrayDefault .. | .arrayFixed .. | .arrayGet .. | .arraySet .. | .let_ ..
  | .br .. | .brIf .. | .brTable .. | .brOnNull .. | .brOnNonNull .. | .brOnCast ..
  | .brOnCastFail .. | .return_ _ | .sequence _ | .select .. => simp [scalarCode] at h

theorem binopCode_run (o : Wax.Binop) (k : Scalar) (env : Wax.Elab.Env) (st : Wax.Elab.St) :
    ((Wax.Elab.binopCode o k.core).run env).run st =
      match specBinop o k with
      | some w => .ok ([w], st)
      | none => ((Wax.Elab.binopCode o k.core).run env).run st := by
  rcases o with _ | _ | _ | (_ | (_ | _)) | (_ | _) | _ | _ | _ | _ | (_ | _) | _ | _ |
    (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) <;> cases k <;> rfl

theorem expectSub_run (k : Scalar) (env : Wax.Elab.Env) (st : Wax.Elab.St) :
    ((Wax.Elab.expectSub k.core k.core).run env).run st = .ok ((), st) := by
  cases k <;> rfl

@[simp] theorem isNum_core (k : Scalar) : Wax.Elab.isNum k.core = true := by cases k <;> rfl

theorem binopResult_core (o : Wax.Binop) (k : Scalar) :
    (binopResult o k).core = if Wax.Elab.isComparison o = true then Wax.Elab.VT.i32 else k.core := by
  unfold binopResult; split <;> rfl

theorem frag_value (Γ : ScalarLocals) (ctx : Wax.Elab.FCtx) (env : Wax.Elab.Env)
    (hv : VarsAgree Γ ctx) :
    ∀ fuel (e : Wax.Instr) c k, scalarCode Γ e = some (c, k) → scalarDepth e < fuel →
      ∀ exp st, ((Wax.Elab.value fuel ctx e exp).run env).run st = .ok ((c, k.core), st) := by
  intro fuel
  induction fuel with
  | zero => intro e c k _ h; omega
  | succ n ih =>
    intro e c k he hd exp st
    match e with
    | .get x =>
      simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨i, k'⟩, hx, he⟩ := he
      split at he
      · rename_i hi
        cases he
        have := hv x i k' hx
        simp [Wax.Elab.value, this, Wax.Elab.lookupVar, Wax.Elab.getCode, Wax.Elab.idx,
          Idx.ofNat?, hi]
        rfl
      · cases he
    | .binop o a b =>
      simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨ca, ka⟩, ha, ⟨cb, kb⟩, hb, he⟩ := he
      split at he
      · rename_i hk
        subst hk
        cases hw : specBinop o ka with
        | none => simp [hw] at he
        | some w =>
          simp only [hw, Option.pure_def, Option.bind_some,
            Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [scalarDepth] at hd
          have hfa := flexible_false ha
          have hia := ih a ca ka ha (by omega)
          have hib := ih b cb ka hb (by omega)
          simp only [Wax.Elab.value, hfa, Bool.not_false, ↓reduceIte]
          simp [hia, hib, binopResult_core]
          revert hw
          rcases o with _ | _ | _ | (_ | (_ | _)) | (_ | _) | _ | _ | _ | _ | (_ | _) | _ | _ |
            (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) <;> cases ka <;>
            intro hw <;> simp [specBinop] at hw <;> subst hw <;> rfl
      · cases he
    | .unop .not a =>
      simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨ca, ka⟩, ha, he⟩ := he
      simp only [scalarDepth] at hd
      have hia := ih a ca ka ha (by omega)
      cases ka <;> simp [Option.pure_def] at he <;> obtain ⟨rfl, rfl⟩ := he <;>
        simp [Wax.Elab.value, hia] <;> rfl
    | .unop .neg a =>
      simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨ca, ka⟩, ha, he⟩ := he
      simp only [scalarDepth] at hd
      have hia := ih a ca ka ha (by omega)
      match a, ha, hia with
      | .get _, _, hia | .binop .., _, hia | .unop .not _, _, hia | .unop .neg _, _, hia =>
        cases ka <;> simp [Option.pure_def] at he <;> obtain ⟨rfl, rfl⟩ := he <;>
          simp [Wax.Elab.value, hia] <;> rfl
      | .unop .pos _, h, _ | .int _, h, _ | .float _, h, _ | .char _, h, _ | .block .., h, _
      | .loop .., h, _ | .while_ .., h, _ | .if_ .., h, _ | .unreachable, h, _ | .nop, h, _
      | .hole, h, _ | .null, h, _ | .set .., h, _ | .tee .., h, _ | .call .., h, _
      | .tailCall .., h, _ | .string .., h, _ | .cast .., h, _ | .test .., h, _
      | .nonNull _, h, _ | .struct .., h, _ | .structDefault _, h, _ | .structGet .., h, _
      | .structSet .., h, _ | .array .., h, _ | .arrayDefault .., h, _ | .arrayFixed .., h, _
      | .arrayGet .., h, _ | .arraySet .., h, _ | .let_ .., h, _ | .br .., h, _
      | .brIf .., h, _ | .brTable .., h, _ | .brOnNull .., h, _ | .brOnNonNull .., h, _
      | .brOnCast .., h, _ | .brOnCastFail .., h, _ | .return_ _, h, _ | .sequence _, h, _
      | .select .., h, _ => simp [scalarCode] at h
    | .unop .pos a => simp [scalarCode] at he
    | .int _ | .float _ | .char _ | .block .. | .loop .. | .while_ .. | .if_ .. | .unreachable
    | .nop | .hole | .null | .set .. | .tee .. | .call .. | .tailCall .. | .string .. | .cast ..
    | .test .. | .nonNull _ | .struct .. | .structDefault _ | .structGet .. | .structSet ..
    | .array .. | .arrayDefault .. | .arrayFixed .. | .arrayGet .. | .arraySet .. | .let_ ..
    | .br .. | .brIf .. | .brTable .. | .brOnNull .. | .brOnNonNull .. | .brOnCast ..
    | .brOnCastFail .. | .return_ _ | .sequence _ | .select .. => simp [scalarCode] at he

/-! ## The full dispatcher -/

theorem codeCore_append (renv : Resolve.Env) (ls : Resolve.Labels) (a b : List Target.TInstr)
    (x y : List Silmaril.Wasm.Instr) (ha : codeCore renv ls a = some x) (hb : codeCore renv ls b = some y) :
    codeCore renv ls (a ++ b) = some (x ++ y) := by
  simp only [codeCore] at *
  induction a generalizing x with
  | nil => simp at ha; subst ha; simpa using hb
  | cons i is ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ha
    obtain ⟨w, hw, ws, hws, rfl⟩ := ha
    simp [List.mapM_cons, hw, ih ws hws]

theorem attach_empty (remap : String → String) (code : List Target.TInstr) :
    Lower.attachHintsLast remap {} code = .ok code := rfl

theorem fullBinop_core (renv : Resolve.Env) (ls : Resolve.Labels) (o : Wax.Binop) (k : Scalar)
    (w : Silmaril.Wasm.Instr) (h : specBinop o k = some w) :
    ∃ ti, Lower.binop (embedBinop o) k.full = .ok ti ∧ fullInstrCore renv ls ti = some w := by
  revert h
  rcases o with _ | _ | _ | (_ | (_ | _)) | (_ | _) | _ | _ | _ | _ | (_ | _) | _ | _ |
    (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) | (_ | (_ | _)) <;> cases k <;>
    intro h <;> simp [specBinop] at h <;> subst h <;> exact ⟨_, rfl, rfl⟩

theorem localGet_core (renv : Resolve.Env) (ls : Resolve.Labels) (w : String) (i : Nat)
    (hi : i < 2 ^ 32) (hr : renv.locals.resolve "local" (.id w) = .ok i) :
    fullInstrCore renv ls (.localGet (.id w)) = some (.localGet ⟨⟨i, hi⟩⟩) := by
  simp [fullInstrCore, Resolve.plain, hr, Bridge.toCoreInstr, Bridge.toCoreIdx, hi]
  rfl

/-- Unfold the lowering monad's plumbing. -/
macro "unfold_m" : tactic => `(tactic| simp [ReaderT.run, StateT.run, read, readThe,
  MonadReaderOf.read, ReaderT.read, get, getThe, MonadStateOf.get, StateT.get, bind, ReaderT.bind,
  StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
  MonadLift.monadLift, Lower.liftE, Lower.attachHintsLast, Lower.Hints.isEmpty,
  Lower.operandType] at *)

theorem typedAs_not_lit {T : Typing} {Γ : ScalarLocals} {a : Wax.Instr} {τa : TypedInstr}
    (h : TypedAs T Γ a τa) : (∀ s, τa.desc ≠ .int s) ∧ (∀ s, τa.desc ≠ .float s) := by
  match a with
  | .get _ => obtain ⟨-, ⟨l, hd⟩, -⟩ := h; simp [hd]
  | .binop .. => obtain ⟨-, ⟨l, _, _, hd, -⟩, -⟩ := h; simp [hd]
  | .unop .. => obtain ⟨-, ⟨l, _, hd, -⟩, -⟩ := h; simp [hd]
  | .int _ | .float _ | .char _ | .block .. | .loop .. | .while_ .. | .if_ .. | .unreachable
  | .nop | .hole | .null | .set .. | .tee .. | .call .. | .tailCall .. | .string .. | .cast ..
  | .test .. | .nonNull _ | .struct .. | .structDefault _ | .structGet .. | .structSet ..
  | .array .. | .arrayDefault .. | .arrayFixed .. | .arrayGet .. | .arraySet .. | .let_ ..
  | .br .. | .brIf .. | .brTable .. | .brOnNull .. | .brOnNonNull .. | .brOnCast ..
  | .brOnCastFail .. | .return_ _ | .sequence _ | .select .. => simp [TypedAs] at h

theorem typedAs_valType {T : Typing} {Γ : ScalarLocals} {a : Wax.Instr} {τa : TypedInstr}
    {c : List Silmaril.Wasm.Instr} {k : Scalar} (h : TypedAs T Γ a τa)
    (ha : scalarCode Γ a = some (c, k)) : T.valType? τa = some k.full := by
  cases a <;> simp only [TypedAs] at h <;> exact h.2.2 _ _ ha

theorem neg_branch (lanes : List Lower.LowerLane) (rec : TypedInstr → Lower.LowerM (List Target.TInstr))
    (l : Loc) (τa : TypedInstr) (ann : Annot) (h : Hints)
    (hnl : (∀ s, τa.desc ≠ .int s) ∧ (∀ s, τa.desc ≠ .float s)) :
    Lower.lowerDescWith lanes rec (.mk (.unOp ⟨.neg, l⟩ τa) ann h) =
      (do let _ ← (read : Lower.LowerM Typing); let ty ← Lower.operandType τa
          Lower.liftE (Lower.negCode ty (← rec τa))) := by
  obtain ⟨da, anna, ha⟩ := τa
  simp only [Instr.desc] at hnl
  cases da <;> simp_all [Lower.lowerDescWith, Instr.desc]

/-- Finish a dispatcher step: unfold the monad and use the hypotheses in context. -/
macro "lower_finish" : tactic => `(tactic| (
  (try unfold_m); (try simp [*]); (try unfold_m);
  (try simp [*, Lower.negCode, Lower.notCode]);
  (try simp [ReaderT.pure, StateT.pure, Except.pure, pure, Functor.map, StateT.map, Except.map]);
  (try rfl)))

theorem full_lower (lanes : List Lower.LowerLane) (T : Typing) (Γ : ScalarLocals)
    (renv : Resolve.Env) (ls : Resolve.Labels) (s : Lower.LState) (hl : LocalsAgree Γ s renv) :
    ∀ n (e : Wax.Instr) c k (τ : TypedInstr), scalarCode Γ e = some (c, k) → TypedAs T Γ e τ →
      scalarDepth e < n →
      ∃ code, ((Lower.lowerAt lanes n τ).run T).run s = .ok (code, s) ∧
        codeCore renv ls code = some c := by
  intro n
  induction n with
  | zero => intro e c k τ _ _ h; omega
  | succ n ih =>
    intro e c k τ he ht hd
    match e with
    | .get x =>
      simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨i, k'⟩, hx, he⟩ := he
      split at he
      · rename_i hi
        cases he
        obtain ⟨w, hw, hr⟩ := hl x i k' hx
        obtain ⟨hh, ⟨l, hdesc⟩, -⟩ := ht
        obtain ⟨d, ann, h⟩ := τ
        simp only [Instr.hints, Instr.desc] at hh hdesc
        subst hh hdesc
        refine ⟨[.localGet (.id w)], ?_, ?_⟩
        · simp [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Instr.hints]
          unfold_m
          simp [hw]
          rfl
        · simp [codeCore, localGet_core renv ls w i hi hr]
      · cases he
    | .binop o a b =>
      simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨⟨ca, ka⟩, ha, ⟨cb, kb⟩, hb, he⟩ := he
      split at he
      · rename_i hk
        subst hk
        cases hw : specBinop o ka with
        | none => simp [hw] at he
        | some w =>
          simp only [hw, Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp only [scalarDepth] at hd
          obtain ⟨hh, ⟨l, τa, τb, hdesc, hta, htb⟩, -⟩ := ht
          obtain ⟨ca', hra, hca⟩ := ih a ca ka τa ha hta (by omega)
          obtain ⟨cb', hrb, hcb⟩ := ih b cb ka τb hb htb (by omega)
          have hva : T.valType? τa = some ka.full := by
            cases a <;> simp only [TypedAs] at hta <;> exact hta.2.2 _ _ ha
          obtain ⟨ti, hti, hwi⟩ := fullBinop_core renv ls o ka w hw
          obtain ⟨d, ann, h⟩ := τ
          simp only [Instr.hints, Instr.desc] at hh hdesc
          subst hh hdesc
          refine ⟨ca' ++ cb' ++ [ti], ?_, ?_⟩
          · simp [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Instr.hints]
            unfold_m
            cases ka <;> simp only [Scalar.full] at hva hti <;>
              simp [hva, hra, hrb, hti] <;> unfold_m <;> simp [hva, hra, hrb, hti] <;>
              simp [ReaderT.pure, StateT.pure, Except.pure, pure, hti, Functor.map,
                StateT.map, Except.map] <;> rfl
          · have := codeCore_append _ _ _ _ _ _ (codeCore_append _ _ _ _ _ _ hca hcb)
              (show codeCore renv ls [ti] = some [w] by simp [codeCore, hwi])
            simpa [List.append_assoc] using this
      · cases he
    | .unop op a =>
      simp only [scalarDepth] at hd
      obtain ⟨hh, ⟨l, τa, hdesc, hta⟩, -⟩ := ht
      obtain ⟨d, ann, h⟩ := τ
      simp only [Instr.hints, Instr.desc] at hh hdesc
      subst hh hdesc
      have hnl := typedAs_not_lit hta
      cases op with
      | pos => simp [scalarCode] at he
      | not =>
        simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨ca, ka⟩, ha, he⟩ := he
        obtain ⟨ca', hra, hca⟩ := ih a ca ka τa ha hta (by omega)
        have hva := typedAs_valType hta ha
        cases ka <;> simp [Option.pure_def] at he <;> obtain ⟨rfl, rfl⟩ := he <;>
          simp only [Scalar.full] at hva
        · refine ⟨ca' ++ [.unOp (.i32 .eqz)], ?_, ?_⟩
          · simp [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Instr.hints, embedUnop]
            lower_finish
          · exact codeCore_append _ _ _ _ _ _ hca rfl
        · refine ⟨ca' ++ [.unOp (.i64 .eqz)], ?_, ?_⟩
          · simp [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Instr.hints, embedUnop]
            lower_finish
          · exact codeCore_append _ _ _ _ _ _ hca rfl
      | neg =>
        simp only [scalarCode, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨⟨ca, ka⟩, ha, he⟩ := he
        obtain ⟨ca', hra, hca⟩ := ih a ca ka τa ha hta (by omega)
        have hva := typedAs_valType hta ha
        cases ka <;> simp [Option.pure_def] at he <;> obtain ⟨rfl, rfl⟩ := he <;>
          simp only [Scalar.full] at hva
        · refine ⟨[.const (.i32 "0")] ++ ca' ++ [.binOp (.i32 .sub)], ?_, ?_⟩
          · simp only [Lower.lowerAt, embedUnop, neg_branch lanes _ l τa ann {} hnl]
            lower_finish
          · exact codeCore_append _ _ _ _ _ _ (codeCore_append _ _ _ _ _ _
              (show codeCore renv ls [.const (.i32 "0")] = some [.intConst .i32 0] from rfl) hca) rfl
        · refine ⟨[.const (.i64 "0")] ++ ca' ++ [.binOp (.i64 .sub)], ?_, ?_⟩
          · simp only [Lower.lowerAt, embedUnop, neg_branch lanes _ l τa ann {} hnl]
            lower_finish
          · exact codeCore_append _ _ _ _ _ _ (codeCore_append _ _ _ _ _ _
              (show codeCore renv ls [.const (.i64 "0")] = some [.intConst .i64 0] from rfl) hca) rfl
        · refine ⟨ca' ++ [.unOp (.f32 .neg)], ?_, ?_⟩
          · simp only [Lower.lowerAt, embedUnop, neg_branch lanes _ l τa ann {} hnl]
            lower_finish
          · exact codeCore_append _ _ _ _ _ _ hca rfl
        · refine ⟨ca' ++ [.unOp (.f64 .neg)], ?_, ?_⟩
          · simp only [Lower.lowerAt, embedUnop, neg_branch lanes _ l τa ann {} hnl]
            lower_finish
          · exact codeCore_append _ _ _ _ _ _ hca rfl
    | .int _ | .float _ | .char _ | .block .. | .loop .. | .while_ .. | .if_ .. | .unreachable
    | .nop | .hole | .null | .set .. | .tee .. | .call .. | .tailCall .. | .string .. | .cast ..
    | .test .. | .nonNull _ | .struct .. | .structDefault _ | .structGet .. | .structSet ..
    | .array .. | .arrayDefault .. | .arrayFixed .. | .arrayGet .. | .arraySet .. | .let_ ..
    | .br .. | .brIf .. | .brTable .. | .brOnNull .. | .brOnNonNull .. | .brOnCast ..
    | .brOnCastFail .. | .return_ _ | .sequence _ | .select .. => simp [scalarCode] at he

end Silmaril.Wasm.Wax.Full.Fragment.Proofs
