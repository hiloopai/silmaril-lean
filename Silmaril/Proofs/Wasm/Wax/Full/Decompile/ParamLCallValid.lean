module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LCallResolve.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValid.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LocalSeqB.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs

@[expose] public section

/-! # Proofs: resolution and validation of the `LCall` family

See `Silmaril.Wasm.Wax.Full.Decompile.Param.LCallValid.Thms` for the statements. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Validate

/-! ## Typing -/

theorem lcTreeTyped_iff {ws : List IntType} {t : IntType} {n : Nat} :
    ∀ c : LCTree t n, LCTreeTyped ws c ↔ c.callsOk ws = true
  | .local k => ⟨fun _ => rfl, fun _ => .local k⟩
  | .lit b => ⟨fun _ => rfl, fun _ => .lit b⟩
  | .bin o a b => by
    simp only [LCTree.callsOk, Bool.and_eq_true, ← lcTreeTyped_iff a, ← lcTreeTyped_iff b]
    exact ⟨fun | .bin _ ha hb => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => .bin o ha hb⟩
  | .call j a b => by
    simp only [LCTree.callsOk, Bool.and_eq_true, beq_iff_eq, ← lcTreeTyped_iff a,
      ← lcTreeTyped_iff b]
    exact ⟨fun | .call _ hj ha hb => ⟨⟨hj, ha⟩, hb⟩,
      fun ⟨⟨hj, ha⟩, hb⟩ => .call j hj ha hb⟩

theorem lcFnTyped_iff (ws : List IntType) (f : LCFn) : LCFnTyped ws f ↔ f.callsOk ws = true := by
  simp [LCFnTyped, LCFn.callsOk, lcTreeTyped_iff]

theorem lcTyped_iff (fs : List (String × LCFn)) : LCTyped fs ↔ lcCallsOk fs = true := by
  simp [LCTyped, lcCallsOk, lcFnTyped_iff]

theorem callsBelow_of_callsOk {ws : List IntType} {t : IntType} {n : Nat} :
    ∀ c : LCTree t n, c.callsOk ws = true → c.callsBelow ws.length = true
  | .local _, _ => rfl
  | .lit _, _ => rfl
  | .bin _ a b, h => by
    simp only [LCTree.callsOk, LCTree.callsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨callsBelow_of_callsOk a h.1, callsBelow_of_callsOk b h.2⟩
  | .call j a b, h => by
    simp only [LCTree.callsOk, LCTree.callsBelow, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h ⊢
    exact ⟨⟨(List.getElem?_eq_some_iff.1 h.1.1).1, callsBelow_of_callsOk a h.1.2⟩,
      callsBelow_of_callsOk b h.2⟩

theorem fn_callsBelow {fs : List (String × LCFn)} (ht : LCTyped fs) {p : String × LCFn}
    (hp : p ∈ fs) : p.2.callsBelow fs.length = true := by
  have h := (lcFnTyped_iff _ _).1 (ht p hp)
  simp only [LCFn.callsOk, LCFn.callsBelow, Bool.and_eq_true, List.all_eq_true] at h ⊢
  have e : (fs.map fun q => q.2.t).length = fs.length := by simp
  exact ⟨fun w hw => e ▸ callsBelow_of_callsOk _ (h.1 w hw),
    e ▸ callsBelow_of_callsOk _ h.2⟩

/-! ## The resolved payload and output -/

theorem multiPayload_lc (fs : List (String × LCFn)) (R : MFn → List Target.BInstr)
    (hR : ∀ p ∈ fs, R p.2.toM = lcBcode p.2) : multiPayload (lcFns fs) R = lcPayload fs := by
  simp only [multiPayload, lcPayload, lcFns, List.map_map, List.zipIdx_map]
  congr 1
  exact List.map_congr_left fun p hp => by simp only [Function.comp]; rw [hR p hp]; rfl

/-- The body chosen for an `MFn`: that of a function of `fs` with this `MFn`, if any. -/
noncomputable def lcR (fs : List (String × LCFn)) (m : MFn) : List Target.BInstr :=
  open Classical in
  if h : ∃ p ∈ fs, p.2.toM = m then lcBcode h.choose.2 else []

theorem lcR_eq {fs : List (String × LCFn)} (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true)
    {p : String × LCFn} (hp : p ∈ fs) : lcR fs p.2.toM = lcBcode p.2 := by
  have h : ∃ q ∈ fs, q.2.toM = p.2.toM := ⟨p, hp, rfl⟩
  simp only [lcR, h, dite_true]
  obtain ⟨hq, he⟩ := h.choose_spec
  have h1 := resolvesBodyC_toM h.choose.2 (hc _ hq)
  have h2 := resolvesBodyC_toM p.2 (hc _ hp)
  rw [he] at h1
  exact ResolvesBodyC.unique h1 h2

theorem resolve_lc (fs : List (String × LCFn))
    (hc : ∀ p ∈ fs, p.2.callsBelow fs.length = true) :
    Resolve.module_ {} (multiLowered (lcFns fs)) = .ok (lcOutput fs) := by
  have h := resolve_multiLowered_output (lcFns fs) (lcR fs) fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    simp only [lcFns, List.length_map]
    rw [lcR_eq hc hp]
    exact resolvesBodyC_toM p.2 (hc p hp)
  rw [h, multiOutput, multiPayload_lc fs (lcR fs) fun p hp => lcR_eq hc hp]
  rfl

/-! ## Function bodies in the declarative judgement -/

theorem defaultable_bval (t : IntType) : defaultable (bval t) = true := by cases t <;> rfl

theorem pushes_bcode {C : Ctx} {ws : List IntType} {t : IntType} {n : Nat}
    (hl : LocalsAt C (bval t) n)
    (hcall : ∀ j, ws[j]? = some t → C.funcSig? j = some ([bval t, bval t], [bval t])) :
    ∀ c : LCTree t n, LCTreeTyped ws c → Pushes C (bval t) c.bcode
  | .local k, _ => pushes_localGet (hl k.val k.isLt) (defaultable_bval t)
  | .lit b, _ => by
    have hp : plainType? C (.const (lcConst t b)) = some ([], [bval t]) := by cases t <;> rfl
    exact pushes_instr (fun ι => InstrT.plain (ι := ι) rfl hp) rfl
  | .bin o a b, .bin _ ha hb => by
    have hp : plainType? C (.binOp (tnum t o)) = some ([bval t, bval t], [bval t]) := by
      cases t <;> cases o <;> rfl
    exact pushes_op2 (pushes_bcode hl hcall a ha) (pushes_bcode hl hcall b hb)
      (fun ι => InstrT.plain (ι := ι) (by cases t <;> rfl) hp) rfl
  | .call j a b, .call _ hj ha hb =>
    pushes_op2 (pushes_bcode hl hcall a ha) (pushes_bcode hl hcall b hb)
      (fun ι => InstrT.plain (ι := ι) rfl (hcall j hj)) rfl

theorem lcBcode_eq (f : LCFn) :
    lcBcode f = writesCode (f.ws.map fun w => (w.1.val, w.2.bcode)) ++ f.e.bcode := by
  simp [lcBcode, writesCode, List.flatMap_map]

theorem bodyB_lc {C : Ctx} {ws : List IntType} {f : LCFn}
    (hl : LocalsAt C (bval f.t) (2 + f.nl)) (hr : C.returns = [bval f.t])
    (hcall : ∀ j, ws[j]? = some f.t → C.funcSig? j = some ([bval f.t, bval f.t], [bval f.t]))
    (ht : LCFnTyped ws f) (n : Nat) : BodyB C n (lcBcode f) := by
  rw [lcBcode_eq]
  have hl' : LocalsAt { C with labels := [C.returns] } (bval f.t) (2 + f.nl) := hl
  refine bodyB_writes_then hr (fun w hw => ?_) (pushes_bcode hl' hcall f.e ht.2) n
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
  exact ⟨bval f.t, hl x.1.val x.1.isLt, pushes_bcode hl' hcall x.2 (ht.1 x hx)⟩

/-! ## The resolved bodies' instructions -/

/-- The instructions that occur in resolved `LCall` bodies. -/
def FlatI (i : Target.BInstr) : Prop :=
  (∃ k, i = .localGet k) ∨ (∃ k, i = .localSet k) ∨ (∃ b, i = .const b) ∨
    (∃ o, i = .binOp o) ∨ (∃ j, i = .call j)

theorem flatI_bcode {t : IntType} {n : Nat} : ∀ (c : LCTree t n), ∀ i ∈ c.bcode, FlatI i
  | .local _, i, hi => by simp [LCTree.bcode] at hi; exact .inl ⟨_, hi⟩
  | .lit _, i, hi => by simp [LCTree.bcode] at hi; exact .inr (.inr (.inl ⟨_, hi⟩))
  | .bin _ a b, i, hi => by
    simp only [LCTree.bcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact flatI_bcode a i hi
    · exact flatI_bcode b i hi
    · exact .inr (.inr (.inr (.inl ⟨_, rfl⟩)))
  | .call _ a b, i, hi => by
    simp only [LCTree.bcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact flatI_bcode a i hi
    · exact flatI_bcode b i hi
    · exact .inr (.inr (.inr (.inr ⟨_, rfl⟩)))

theorem flatI_lcBcode (f : LCFn) : ∀ i ∈ lcBcode f, FlatI i := by
  intro i hi
  simp only [lcBcode, List.mem_append, List.mem_flatMap, List.mem_singleton] at hi
  rcases hi with ⟨w, -, hi | rfl⟩ | hi
  · exact flatI_bcode w.2 i hi
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact flatI_bcode f.e i hi

theorem structured_flatI {i : Target.BInstr} (h : FlatI i) : structured i = false := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem fragF2_flatI {i : Target.BInstr} (h : FlatI i) : fragF2 i = true := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem fragF2T_of_all : ∀ l : List Target.BInstr, (∀ i ∈ l, fragF2 i = true) →
    fragF2T l = true
  | [], _ => rfl
  | [i], h => by simp [fragF2T, h i (by simp)]
  | i :: j :: l, h => by
    simp only [fragF2T, h i (by simp), Bool.true_and]
    exact fragF2T_of_all (j :: l) fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem fragF2T_lcBcode (f : LCFn) : fragF2T (lcBcode f) = true :=
  fragF2T_of_all _ fun i hi => fragF2_flatI (flatI_lcBcode f i hi)

theorem preorder_flat : ∀ l : List Target.BInstr, (∀ i ∈ l, structured i = false) →
    Target.preorderList l = l
  | [], _ => rfl
  | i :: l, h => by
    have hi := h i (List.mem_cons_self ..)
    have ih := preorder_flat l fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases i <;> simp_all [Target.preorderList, Target.Instr.preorder, structured]

theorem exprProposals_lcBcode (f : LCFn) : Target.exprProposals (lcBcode f) = [] := by
  rw [Target.exprProposals, preorder_flat _ fun i hi => structured_flatI (flatI_lcBcode f i hi),
    List.flatMap_eq_nil_iff]
  intro i hi
  rcases flatI_lcBcode f i hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rfl

/-! ## The module -/

/-- The type environment of the two-type section. -/
abbrev tenv : TypeEnv := TypeEnv.ofGroups [mgroup .i32, mgroup .i64]

theorem funcType_lc (t : IntType) :
    Ctx.funcType? { types := tenv.types } (tyNum t) = some ([bval t, bval t], [bval t]) := by
  cases t <;> decide +kernel

theorem funcs_lc (fs : List (String × LCFn)) (cd : Bool) :
    (moduleCtx (lcPayload fs) cd).funcs = (fs.map fun p => tyNum p.2.t).toArray := by
  simp only [moduleCtx, Target.Module.funcTypes]
  show ([] ++ _).toArray = _
  simp [lcPayload]

theorem proposals_bval (t : IntType) : (bval t).proposals = [] := by cases t <;> rfl

theorem proposals_lc (fs : List (String × LCFn)) : (lcPayload fs).proposals = [] := by
  have hcode : (lcPayload fs).code.flatMap (fun c => c.locals.flatMap (·.proposals) ++
      Target.exprProposals c.body) = [] := by
    simp only [lcPayload, List.flatMap_map, List.flatMap_eq_nil_iff]
    intro p _
    simp [exprProposals_lcBcode, proposals_bval]
  simp only [Target.Module.proposals, hcode]
  simp only [lcPayload]
  decide +kernel

theorem checkDecls_lc (fs : List (String × LCFn)) (ht : LCTyped fs) (cd : Bool) :
    checkDecls (lcPayload fs) (moduleCtx (lcPayload fs) cd) = .ok () ↔
      (fs.map Prod.fst).Nodup := by
  have h := checkDecls_multiPayload (lcFns fs) (lcR fs) cd
  rw [multiPayload_lc fs (lcR fs) fun p hp => lcR_eq (fun q hq => fn_callsBelow ht hq) hp] at h
  simpa [lcFns, Function.comp_def] using h

theorem codeTypedB_lc (fs : List (String × LCFn)) (ht : LCTyped fs) (cd : Bool) :
    ∀ p ∈ (lcPayload fs).code.zipIdx, CodeTypedB (lcPayload fs) cd p := by
  intro p hp
  obtain ⟨hi, hp1⟩ := List.mem_zipIdx' hp
  have hi' : p.2 < fs.length := by simpa [lcPayload] using hi
  set q := fs[p.2]
  have hq : q ∈ fs := List.getElem_mem hi'
  have hc : p.1 = { locals := List.replicate q.2.nl (bval q.2.t), body := lcBcode q.2 } := by
    rw [hp1]; simp [lcPayload, q]
  have hfn : (lcPayload fs).functions[p.2]! = tyNum q.2.t := by simp [lcPayload, hi', q]
  have hft : ∀ t, (moduleCtx (lcPayload fs) cd).funcType? (tyNum t) =
      some ([bval t, bval t], [bval t]) := funcType_lc
  refine ⟨[bval q.2.t, bval q.2.t], [bval q.2.t], by rw [hfn, hft], ?_, ?_⟩
  · rw [hc]
    cases q.2.t <;> simp [List.all_replicate] <;> exact .inr rfl
  rw [hc]
  refine bodyB_lc (ws := fs.map fun r => r.2.t) (localsAt_params_locals (m := 2) rfl) rfl
    (fun j hj => ?_) (ht q hq) _
  simp only [Ctx.funcSig?, funcs_lc]
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hj
  obtain ⟨r, hr, hrt⟩ := hj
  simp only [List.getElem?_toArray, List.getElem?_map, hr, Option.map_some, Option.bind_eq_bind,
    Option.bind_some, hrt]
  exact funcType_lc q.2.t

theorem checkModule_lc (fs : List (String × LCFn)) (ht : LCTyped fs) (cd : Bool) :
    checkModule (lcPayload fs) cd = .ok ↔ (fs.map Prod.fst).Nodup := by
  have hf : ∀ c ∈ (lcPayload fs).code, fragF2T c.body = true := by
    intro c hc
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc
    exact fragF2T_lcBcode p.2
  rw [checkModule_ok_iff_bodyB hf]
  have hT : checkTypes (lcPayload fs).types = .ok () := checkTypes_multiPayload [] fun _ => []
  refine ⟨fun h => (checkDecls_lc fs ht cd).1 h.2.2.1, fun hn => ⟨.inr (by simp [proposals_lc]),
    hT, (checkDecls_lc fs ht cd).2 hn, codeTypedB_lc fs ht cd⟩⟩

theorem validate_lc (fs : List (String × LCFn)) (ht : LCTyped fs) (cd : Bool) :
    Pipeline.validate cd (lcOutput fs) = .ok () ↔ (fs.map Prod.fst).Nodup := by
  rw [← checkModule_lc fs ht cd]
  cases h : checkModule (lcPayload fs) cd <;> simp [Pipeline.validate, lcOutput, h]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LCallValidP
