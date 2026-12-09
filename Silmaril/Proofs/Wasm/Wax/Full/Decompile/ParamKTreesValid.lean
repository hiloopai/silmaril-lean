module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValid.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMultiFnOutput
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnOutput.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Validate.CompleteTail.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs

@[expose] public section

/-! # Proofs: the Wax validator on the resolved `KTree` family

See `Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesValid.Thms` for the statements.
* `seqB_kbcode`: a typed tree's resolved code pushes one value of its type, in the declarative
  judgement with bottom types (`DeclBot`'s `SeqB`), in any context with the two parameters,
  reflexive subtyping at `t`, and each typed callee at signature `(t, t) → t` (`TreeCtx`).
* `checkDecls_m`: the declarations of `multiPayload fs R` pass exactly when the export names are
  distinct (any `R`, any context typing the two function types).
* `checkModule_k`: `CompleteTail.checkModule_ok_iff_bodyB` on the resolved payload. The bodies
  are in `fragF2T`, the type section is decided once in the kernel, and every body is `BodyB`
  by `seqB_kbcode`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesValidP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Validate
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeResolve

/-! ## The typed judgement -/

theorem kTreeTyped_iff {ws : List IntType} {t : IntType} :
    ∀ c : KTree t, KTreeTyped ws c ↔ c.callsOk ws = true
  | .param k => ⟨fun _ => rfl, fun _ => .param k⟩
  | .lit b => ⟨fun _ => rfl, fun _ => .lit b⟩
  | .bin o a b => by
    simp only [KTree.callsOk, Bool.and_eq_true, ← kTreeTyped_iff a, ← kTreeTyped_iff b]
    exact ⟨fun | .bin _ ha hb => ⟨ha, hb⟩, fun ⟨ha, hb⟩ => .bin o ha hb⟩
  | .call j a b => by
    simp only [KTree.callsOk, Bool.and_eq_true, beq_iff_eq, ← kTreeTyped_iff a,
      ← kTreeTyped_iff b]
    exact ⟨fun | .call _ hj ha hb => ⟨⟨hj, ha⟩, hb⟩, fun ⟨⟨hj, ha⟩, hb⟩ => .call j hj ha hb⟩

/-! ## The code of a typed tree -/

theorem seqB_append {C : Ctx} : ∀ {ι ι₁ ι₂ : Init} {l₁ l₂ : List Target.BInstr}
    {a b c : List Opd}, SeqB C ι l₁ a b ι₁ → SeqB C ι₁ l₂ b c ι₂ → SeqB C ι (l₁ ++ l₂) a c ι₂
  | _, _, _, _, _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, _, _, _, _, .cons hi hr, h₂ => .cons hi (seqB_append hr h₂)

theorem seqB_one {C : Ctx} {ι : Init} {i : Target.BInstr} {a b : List Target.BValType}
    (h : InstrT C ι i a b ι) (hs : structured i = false) (hm : C.OMatchesL (a.map .val) a)
    (pre : List Opd) : SeqB C ι [i] (pre ++ a.map .val) (pre ++ b.map .val) ι :=
  .cons (.lift h hm hs) .nil

/-- The context facts a tree's code needs. -/
structure TreeCtx (C : Ctx) (ws : List IntType) (t : IntType) : Prop where
  l0 : C.locals[0]? = some (bval t)
  l1 : C.locals[1]? = some (bval t)
  call : ∀ j, ws[j]? = some t → C.funcSig? j = some ([bval t, bval t], [bval t])

theorem om1 {C : Ctx} (t : Target.BValType) : C.OMatchesL [.val t] [t] := ⟨Or.inl rfl, trivial⟩

theorem om2 {C : Ctx} (t : Target.BValType) : C.OMatchesL [.val t, .val t] [t, t] :=
  ⟨Or.inl rfl, Or.inl rfl, trivial⟩

/-- **A typed tree's code pushes one value of its type**, from any state. -/
theorem seqB_kbcode {C : Ctx} {ws : List IntType} {t : IntType} (hC : TreeCtx C ws t)
    (ι : Init) : ∀ c : KTree t, KTreeTyped ws c → ∀ pre : List Opd,
      SeqB C ι (kbcode c) pre (pre ++ [.val (bval t)]) ι
  | .param k, _, pre => by
    have hk : C.locals[k.val]? = some (bval t) := by
      obtain ⟨k, hk⟩ := k
      match k, hk with
      | 0, _ => exact hC.l0
      | 1, _ => exact hC.l1
    have := seqB_one (InstrT.localGet (ι := ι) hk (Or.inl (by cases t <;> rfl))) rfl trivial pre
    simpa [kbcode] using this
  | .lit b, _, pre => by
    have hp : plainType? C (.const (bconst t b)) = some ([], [bval t]) := by cases t <;> rfl
    have := seqB_one (InstrT.plain (ι := ι) rfl hp) rfl trivial pre
    simpa [kbcode] using this
  | .bin o a b, .bin _ ha hb, pre => by
    have hp : plainType? C (.binOp (tnum t o)) = some ([bval t, bval t], [bval t]) := by
      cases t <;> cases o <;> rfl
    have h3 := seqB_one (InstrT.plain (ι := ι) (by cases t <;> rfl) hp) rfl (om2 _) pre
    have h1 := seqB_kbcode hC ι a ha pre
    have h2 := seqB_kbcode hC ι b hb (pre ++ [.val (bval t)])
    simp only [kbcode]
    refine seqB_append (seqB_append h1 h2) ?_
    simpa using h3
  | .call j a b, .call _ hj ha hb, pre => by
    have hp : plainType? C (.call j) = some ([bval t, bval t], [bval t]) := hC.call j hj
    have h3 := seqB_one (InstrT.plain (ι := ι) rfl hp) rfl (om2 _) pre
    have h1 := seqB_kbcode hC ι a ha pre
    have h2 := seqB_kbcode hC ι b hb (pre ++ [.val (bval t)])
    simp only [kbcode]
    refine seqB_append (seqB_append h1 h2) ?_
    simpa using h3

/-- **The body of a typed tree is `BodyB`**, with result `t`. -/
theorem bodyB_kbcode {C : Ctx} {ws : List IntType} {t : IntType} (hC : TreeCtx C ws t)
    (hr : C.returns = [bval t]) (n : Nat) (c : KTree t) (hc : KTreeTyped ws c) :
    BodyB C n (kbcode c) := by
  have hC' : TreeCtx { C with labels := [C.returns] } ws t := ⟨hC.l0, hC.l1, hC.call⟩
  refine ⟨_, .intro (by simpa using seqB_kbcode hC' _ c hc []) ?_⟩
  rw [hr]
  exact om1 _

/-! ## Fragments and proposals -/

theorem mem_kbcode {t : IntType} : ∀ (c : KTree t), ∀ i ∈ kbcode c,
    (∃ k, i = .localGet k) ∨ (∃ b, i = .const b) ∨ (∃ o, i = .binOp o) ∨ (∃ j, i = .call j)
  | .param k, i, hi => by simp [kbcode] at hi; exact .inl ⟨_, hi⟩
  | .lit b, i, hi => by simp [kbcode] at hi; exact .inr (.inl ⟨_, hi⟩)
  | .bin o a b, i, hi => by
    simp only [kbcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact mem_kbcode a i hi
    · exact mem_kbcode b i hi
    · exact .inr (.inr (.inl ⟨_, rfl⟩))
  | .call j a b, i, hi => by
    simp only [kbcode, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact mem_kbcode a i hi
    · exact mem_kbcode b i hi
    · exact .inr (.inr (.inr ⟨_, rfl⟩))

theorem fragF2T_of_all : ∀ l : List Target.BInstr, (∀ i ∈ l, fragF2 i = true) →
    fragF2T l = true
  | [], _ => rfl
  | [i], h => by simp [fragF2T, h i (by simp)]
  | i :: j :: l, h => by
    simp only [fragF2T, h i (by simp), Bool.true_and]
    exact fragF2T_of_all (j :: l) fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem fragF2T_kbcode {t : IntType} (c : KTree t) : fragF2T (kbcode c) = true := by
  refine fragF2T_of_all _ fun i hi => ?_
  rcases mem_kbcode c i hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem preorder_flat : ∀ l : List Target.BInstr, (∀ i ∈ l, structured i = false) →
    Target.preorderList l = l
  | [], _ => rfl
  | i :: l, h => by
    have hi := h i (List.mem_cons_self ..)
    have ih := preorder_flat l fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases i <;> simp_all [Target.preorderList, Target.Instr.preorder, structured]

theorem exprProposals_kbcode {t : IntType} (c : KTree t) :
    Target.exprProposals (kbcode c) = [] := by
  have hs : ∀ i ∈ kbcode c, structured i = false := fun i hi => by
    rcases mem_kbcode c i hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  rw [Target.exprProposals, preorder_flat _ hs, List.flatMap_eq_nil_iff]
  intro i hi
  rcases mem_kbcode c i hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-! ## The module's types and declarations -/

/-- The type environment of the two-type section. -/
abbrev tenv : TypeEnv := TypeEnv.ofGroups [mgroup .i32, mgroup .i64]

theorem ok_of_toBool {ε : Type} {e : Except ε Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | error _ => simp [Except.toBool] at h
  | ok u => rfl

theorem checkTypes_m : checkTypes [mgroup .i32, mgroup .i64] = .ok () :=
  ok_of_toBool (by decide +kernel)

theorem funcType_m (t : IntType) :
    Ctx.funcType? { types := tenv.types } (tyNum t) = some ([bval t, bval t], [bval t]) := by
  cases t <;> decide +kernel

theorem forIn_ok {α ε : Type} : ∀ (l : List α) (f : α → PUnit → Except ε (ForInStep PUnit)),
    (∀ x ∈ l, f x PUnit.unit = .ok (.yield PUnit.unit)) → forIn l PUnit.unit f = .ok PUnit.unit
  | [], _, _ => rfl
  | x :: l, f, h => by
    rw [List.forIn_cons, h x (List.mem_cons_self ..)]
    exact forIn_ok l f fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem names_m (fs : List (String × MFn)) :
    (fs.zipIdx.map fun x => ({ name := x.1.1, kind := .func, index := x.2 } : Target.Export)).map
      (·.name) = fs.map Prod.fst := by
  rw [List.map_map]
  exact MultiFnResolveP.zipIdx_map_fst' Prod.fst fs

theorem multiPayload_functions (fs : List (String × MFn)) (R : MFn → List Target.BInstr) :
    (multiPayload fs R).functions = fs.map fun p => tyNum p.2.t := rfl

theorem multiPayload_exports (fs : List (String × MFn)) (R : MFn → List Target.BInstr) :
    (multiPayload fs R).exports =
      fs.zipIdx.map fun x => { name := x.1.1, kind := .func, index := x.2 } := rfl

/-- **The declarations pass exactly when the export names are distinct**, in any context that
types the two function types. -/
theorem checkDecls_m (fs : List (String × MFn)) (R : MFn → List Target.BInstr) (C : Ctx)
    (hC : ∀ t, (C.funcType? (tyNum t)).isSome = true) :
    checkDecls (multiPayload fs R) C = .ok () ↔ (fs.map Prod.fst).Nodup := by
  unfold checkDecls
  simp only [multiPayload_imports, multiPayload_tables, multiPayload_memories, multiPayload_tags,
    multiPayload_globals, multiPayload_elem, multiPayload_data, multiPayload_start]
  rw [forIn_ok (multiPayload fs R).functions]
  rotate_left
  · intro x hx
    simp only [multiPayload, List.mem_map] at hx
    obtain ⟨p, -, rfl⟩ := hx
    simp [hC]; rfl
  rw [forIn_ok (multiPayload fs R).exports]
  rotate_left
  · intro x hx
    simp only [multiPayload, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := (List.mem_zipIdx' hy).1
    have h0 : (multiPayload fs R).funcImportTypes = [] := rfl
    simp only [Target.Module.spaceSize, Target.Module.funcTypes, h0, multiPayload_functions,
      List.nil_append, List.length_map, this, ite_true]
    rfl
  have hl : (multiPayload fs R).code.length = (multiPayload fs R).functions.length := by
    simp [multiPayload]
  simp only [multiPayload_exports, names_m]
  by_cases hn : (fs.map Prod.fst).Nodup <;> simp [hn, hl, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw]

/-! ## The resolved `KTree` payload -/

/-- The resolved payload of `ktreesLowered fs`. -/
noncomputable abbrev kvPayload (fs : List (String × KFn)) : Target.Module :=
  multiPayload (fs.map fun p => (p.1, kmfn p.2)) (MultiFnResolveP.resolvedOf fs.length)

theorem resolvedOf_k {fs : List (String × KFn)} (ht : KTreesTyped fs) {p : String × KFn}
    (hp : p ∈ fs) : MultiFnResolveP.resolvedOf fs.length (kmfn p.2) = kbcode p.2.2 := by
  have hc := callsBelow_of_callsOk p.2.2 ((kTreeTyped_iff _).1 (ht p hp))
  simp only [List.length_map] at hc
  exact MultiFnResolveP.resolvedOf_eq (MultiFnResolveP.ktree (by simp [kmfn]) p.2.2 hc)

/-- The resolver's output of `ktreesLowered fs`, for typed trees. -/
theorem module_k (fs : List (String × KFn)) (ht : KTreesTyped fs) :
    Resolve.module_ {} (ktreesLowered fs) =
      .ok (multiOutput (fs.map fun p => (p.1, kmfn p.2))
        (MultiFnResolveP.resolvedOf fs.length)) := by
  rw [MultiFnResolveP.ktreesLowered_eq]
  refine MultiFnOutputP.module_output _ _ fun p hp => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  simp only [List.length_map]
  rw [resolvedOf_k ht hq]
  have hc := callsBelow_of_callsOk q.2.2 ((kTreeTyped_iff _).1 (ht q hq))
  simp only [List.length_map] at hc
  exact MultiFnResolveP.ktree (by simp [kmfn]) q.2.2 hc

theorem code_k {fs : List (String × KFn)} (ht : KTreesTyped fs) :
    (kvPayload fs).code = fs.map fun p => { locals := [], body := kbcode p.2.2 } := by
  simp only [multiPayload, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  simp only [Function.comp, kmfn, List.replicate_zero]
  rw [← resolvedOf_k ht hp]
  rfl

theorem funcs_k (fs : List (String × KFn)) (cd : Bool) :
    (moduleCtx (kvPayload fs) cd).funcs = (fs.map fun p => tyNum p.2.1).toArray := by
  simp only [moduleCtx, Target.Module.funcTypes]
  show ([] ++ _).toArray = _
  simp [multiPayload, kmfn]

theorem proposals_k {fs : List (String × KFn)} (ht : KTreesTyped fs) :
    (kvPayload fs).proposals = [] := by
  simp only [Target.Module.proposals, code_k ht, multiPayload_types, multiPayload_imports,
    multiPayload_tables, multiPayload_memories, multiPayload_globals, multiPayload_elem,
    multiPayload_data, List.flatMap_map, exprProposals_kbcode, List.flatMap_nil, List.append_nil]
  have h0 : List.flatMap (fun _ => ([] : List Target.Proposal)) fs = [] := by simp
  rw [h0, List.append_nil]
  decide +kernel

/-- **The Wax validator on the resolved `KTree` payload**: for typed trees, the verdict is `ok`
exactly when the export names are distinct. -/
theorem checkModule_k (fs : List (String × KFn)) (ht : KTreesTyped fs) (cd : Bool) :
    checkModule (kvPayload fs) cd = .ok ↔ (fs.map Prod.fst).Nodup := by
  have hcode := code_k ht
  have hf : ∀ c ∈ (kvPayload fs).code, fragF2T c.body = true := by
    rw [hcode]
    intro c hc
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc
    exact fragF2T_kbcode p.2.2
  have hft : ∀ t, (moduleCtx (kvPayload fs) cd).funcType? (tyNum t) =
      some ([bval t, bval t], [bval t]) := funcType_m
  have hnames : ((fs.map fun p => (p.1, kmfn p.2)).map Prod.fst) = fs.map Prod.fst := by
    simp
  have hdecl := checkDecls_m (fs.map fun p => (p.1, kmfn p.2))
    (MultiFnResolveP.resolvedOf fs.length) (moduleCtx (kvPayload fs) cd) (fun t => by simp [hft])
  rw [hnames] at hdecl
  rw [checkModule_ok_iff_bodyB hf]
  refine ⟨fun h => hdecl.1 h.2.2.1, fun hn => ⟨.inr (by simp [proposals_k ht]), checkTypes_m,
    hdecl.2 hn, ?_⟩⟩
  intro p hp
  obtain ⟨hi, hp1⟩ := List.mem_zipIdx' hp
  have hi' : p.2 < fs.length := by simpa [hcode] using hi
  set q := fs[p.2]
  have hq : q ∈ fs := List.getElem_mem hi'
  have hc : p.1 = { locals := [], body := kbcode q.2.2 } := by
    rw [hp1]; simp [hcode, q]
  have hfn : (kvPayload fs).functions[p.2]! = tyNum q.2.1 := by
    simp [multiPayload, kmfn, hi', q]
  refine ⟨[bval q.2.1, bval q.2.1], [bval q.2.1], by rw [hfn, hft], by simp [hc], ?_⟩
  rw [hc]
  refine bodyB_kbcode ⟨by simp, by simp, fun j hj => ?_⟩ rfl _
    q.2.2 (ht q hq)
  simp only [Ctx.funcSig?, funcs_k]
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hj
  obtain ⟨r, hr, hrt⟩ := hj
  simp only [List.getElem?_toArray, List.getElem?_map, hr, Option.map_some, Option.bind_eq_bind,
    Option.bind_some, hrt]
  exact funcType_m q.2.1

/-- The resolver's payload of `ktreesLowered fs`, for typed trees. -/
theorem payload_k {fs : List (String × KFn)} (ht : KTreesTyped fs) {o : Target.Output}
    (ho : Resolve.module_ {} (ktreesLowered fs) = .ok o) : o.payload = kvPayload fs := by
  rw [module_k fs ht] at ho
  cases ho
  rfl

theorem checkModule_ktrees (fs : List (String × KFn)) (ht : KTreesTyped fs) (cd : Bool)
    {o : Target.Output} (ho : Resolve.module_ {} (ktreesLowered fs) = .ok o) :
    checkModule o.payload cd = .ok ↔ (fs.map Prod.fst).Nodup := by
  rw [payload_k ht ho]
  exact checkModule_k fs ht cd

theorem validate_ktrees (fs : List (String × KFn)) (ht : KTreesTyped fs) (cd : Bool)
    {o : Target.Output} (ho : Resolve.module_ {} (ktreesLowered fs) = .ok o) :
    Pipeline.validate cd o = .ok () ↔ (fs.map Prod.fst).Nodup := by
  rw [← checkModule_ktrees fs ht cd ho, Pipeline.validate]
  constructor
  · intro h
    split at h
    · assumption
    · cases h
    · cases h
  · intro h
    rw [h]

theorem checkDecls_multi (fs : List (String × MFn)) (R : MFn → List Target.BInstr) (cd : Bool) :
    checkDecls (multiPayload fs R) (moduleCtx (multiPayload fs R) cd) = .ok () ↔
      (fs.map Prod.fst).Nodup :=
  checkDecls_m fs R _ fun t => by
    have h : (moduleCtx (multiPayload fs R) cd).funcType? (tyNum t) =
        some ([bval t, bval t], [bval t]) := funcType_m t
    simp [h]

theorem resolve_validate_k (fs : List (String × KFn)) (ht : KTreesTyped fs)
    (hn : (fs.map Prod.fst).Nodup) (cd : Bool) :
    ∃ o, Resolve.module_ {} (ktreesLowered fs) = .ok o ∧ Pipeline.validate cd o = .ok () :=
  ⟨_, module_k fs ht, (validate_ktrees fs ht cd (module_k fs ht)).2 hn⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesValidP
