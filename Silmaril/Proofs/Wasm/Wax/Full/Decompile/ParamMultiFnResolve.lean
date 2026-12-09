module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLocShellResolve
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesModule

@[expose] public section

/-! # Proofs: resolution of multi-function modules with direct calls

See `Silmaril.Wasm.Wax.Full.Decompile.Param.MultiFnResolve.Thms` for the statements.
* The closure lemmas lift `LocShellResolve`'s (#9831) to `ResolvesBodyC`. Calls resolve through
  `KTreesResolve.instr_tcall` in the function space `fnSpace nf`.
* `module_out` follows `KTreesModule.module_ktrees` field by field, with `LocShellResolve`'s
  per-function local space `dSpace (2 + nl)`. It gives the whole output `mout`, whose `name` maps
  `MultiFnOutput` puts in closed form. `module_m` is its payload, and `mpayload_eq` closes the
  folds.
* `toCoreModule_m` is the Bridge on the payload; `resolveToCore_multi` composes the two.
* `unique`: the resolved body is a function of the lowered one. The `KTree` instance uses it to
  pick each function's resolved body (`resolvedOf`) and re-derive
  `KTreesModule.resolveToCore_ktrees` (`resolveToCore_ktrees_multi`). -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DResolveP

/-! ## Closure of the body invariant -/

theorem ofL {nf n : Nat} {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBodyL n body bb) : ResolvesBodyC nf n body bb where
  sugar := h.sugar
  check := h.check
  resolve := fun env ls st hl _ => h.resolve env ls st hl
  detach := h.detach
  plain := by
    intro i hi
    have hp := h.plain i hi
    cases i <;> simp_all [PlainNodeL, PlainNodeC] <;> split at hp <;> simp_all

theorem append {nf n : Nat} {b₁ b₂ : List Target.TInstr} {c₁ c₂ : List Target.BInstr}
    (h₁ : ResolvesBodyC nf n b₁ c₁) (h₂ : ResolvesBodyC nf n b₂ c₂) :
    ResolvesBodyC nf n (b₁ ++ b₂) (c₁ ++ c₂) where
  sugar := by rw [sugar_instrs_append, h₁.sugar, h₂.sugar]
  check := by rw [check_append, h₁.check, h₂.check]; rfl
  resolve := by
    intro env ls st hl hf
    have e₁ := h₁.resolve env ls st hl hf
    have e₂ := h₂.resolve env ls st hl hf
    simp only [StateT.run] at e₁ e₂
    simp only [resolve_append, StateT.run, bind, StateT.bind, Except.bind, e₁, e₂, pure,
      StateT.pure, Except.pure]
  detach := by
    intro k
    obtain ⟨k₁, e₁⟩ := h₁.detach k
    obtain ⟨k₂, e₂⟩ := h₂.detach k₁
    exact ⟨k₂, by simp [detach_append, e₁, e₂]⟩
  plain := by
    intro i hi
    rw [preorder_append, List.mem_append] at hi
    rcases hi with hi | hi
    · exact h₁.plain i hi
    · exact h₂.plain i hi

theorem call {nf n j : Nat} (hj : j < nf) : ResolvesBodyC nf n [tcall j] [.call j] where
  sugar := rfl
  check := rfl
  resolve := by
    intro env ls st _ hf
    have := Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesResolve.instr_tcall ls st hf hj
    simp only [Resolve.instrs]
    simp only [StateT.run] at this ⊢
    simp only [bind, StateT.bind, this, pure, StateT.pure, Except.bind, Except.pure]
  detach := fun k => ⟨_, rfl⟩
  plain := by simp [Target.preorderList, Target.Instr.preorder, PlainNodeC, tcall]

theorem const {nf n : Nat} {c : Target.TConst} {bc : Target.BConst}
    (h : Resolve.const c = .ok bc) : ResolvesBodyC nf n [.const c] [.const bc] where
  sugar := rfl
  check := rfl
  resolve := by
    intro env ls st _ _
    simp only [Resolve.instrs, Resolve.instr, Resolve.plain, h]
    rfl
  detach := fun k => ⟨_, rfl⟩
  plain := by simp [Target.preorderList, Target.Instr.preorder, PlainNodeC]

theorem block {nf n : Nat} (t : IntType) {b : List Target.TInstr} {c : List Target.BInstr}
    (h : ResolvesBodyC nf n b c) :
    ResolvesBodyC nf n [.block none (some (.valType (tval t))) b]
      [.block () (some (.valType (bval t))) c] where
  sugar := by simp only [SugarExpand.instrs, SugarExpand.instr, h.sugar, List.append_nil]
  check := by simp only [SugarExpand.checkInstrs, SugarExpand.checkInstr, h.check]; rfl
  resolve := by
    intro env ls st hl hf
    have e := h.resolve env (none :: ls) st hl hf
    simp only [StateT.run] at e
    cases t <;>
    simp only [Resolve.instrs, Resolve.instr, Resolve.blockType, Resolve.normBlockType,
      tval, bval, Resolve.valType, StateT.run, bind, StateT.bind, pure, StateT.pure, StateT.lift,
      Except.bind, Except.pure, e, Resolve.valTypeFuel]
  detach := by
    intro k
    obtain ⟨k', e⟩ := h.detach (k + 1)
    exact ⟨k', by simp [Target.detachList, Target.detachInstr, e]⟩
  plain := by
    intro i hi
    simp only [Target.preorderList, Target.Instr.preorder, List.append_nil, List.mem_cons] at hi
    rcases hi with rfl | hi
    · trivial
    · exact h.plain i hi

theorem ifElse {nf n : Nat} (t : IntType) {th el : List Target.TInstr}
    {ct ce : List Target.BInstr} (ht : ResolvesBodyC nf n th ct) (he : ResolvesBodyC nf n el ce) :
    ResolvesBodyC nf n [.if none (some (.valType (tval t))) th el]
      [.if () (some (.valType (bval t))) ct ce] where
  sugar := by
    simp only [SugarExpand.instrs, SugarExpand.instr, ht.sugar, he.sugar, List.append_nil]
  check := by
    simp only [SugarExpand.checkInstrs, SugarExpand.checkInstr, ht.check, he.check]; rfl
  resolve := by
    intro env ls st hl hf
    have et := ht.resolve env (none :: ls) st hl hf
    have ee := he.resolve env (none :: ls) st hl hf
    simp only [StateT.run] at et ee
    cases t <;>
    simp only [Resolve.instrs, Resolve.instr, Resolve.blockType, Resolve.normBlockType,
      tval, bval, Resolve.valType, StateT.run, bind, StateT.bind, pure, StateT.pure, StateT.lift,
      Except.bind, Except.pure, et, ee, Resolve.valTypeFuel]
  detach := by
    intro k
    obtain ⟨k', et⟩ := ht.detach (k + 1)
    obtain ⟨k'', ee⟩ := he.detach k'
    exact ⟨k'', by simp [Target.detachList, Target.detachInstr, et, ee]⟩
  plain := by
    intro i hi
    simp only [Target.preorderList, Target.Instr.preorder, List.append_nil,
      List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | hi
    · trivial
    · exact ht.plain i hi
    · exact he.plain i hi

/-! ## The module's fields -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesModule
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.LocShellResolveP

theorem fields_eq (fs : List (String × MFn)) :
    (multiLowered fs).fields =
      [ktypeField .i32, ktypeField .i64] ++ fs.zipIdx.map fun (p, i) => mfnLowered i p.2 p.1 :=
  rfl

theorem forIn_funcs_m
    {f : Target.Text.ModuleField → Resolve.Env → Except String (ForInStep Resolve.Env)}
    (hf : ∀ i (q : String × MFn) env, f (mfnLowered i q.2 q.1) env =
      .ok (.yield { env with funcs := env.funcs.push (some (Convert.funcName i)) })) :
    ∀ (L : List ((String × MFn) × Nat)) (env : Resolve.Env),
      forIn (L.map fun (p, i) => mfnLowered i p.2 p.1) env f =
        .ok { env with
          funcs := env.funcs ++ (L.map fun (_, i) => some (Convert.funcName i)).toArray }
  | [], env => by simp; rfl
  | (q, i) :: L, env => by
    simp only [List.map_cons, List.forIn_cons, hf]
    simp only [bind, Except.bind]
    rw [forIn_funcs_m hf L]
    simp [Array.push]

theorem names_zipIdx_m (fs : List (String × MFn)) :
    (fs.zipIdx.map fun x => some (Convert.funcName x.2)) =
      (List.range fs.length).map fun i => some (Convert.funcName i) := by
  rw [show (fun x : (String × MFn) × Nat => some (Convert.funcName x.2)) =
    (fun i => some (Convert.funcName i)) ∘ (·.2) from rfl, ← List.map_map, zipIdx_snd,
    List.range_eq_range']

theorem spaces_m (fs : List (String × MFn)) :
    Resolve.spaces (multiLowered fs).fields = .ok (kenv fs.length) := by
  unfold Resolve.spaces
  simp only [multiLowered, List.forIn_cons, ktypeField, Resolve.fieldImports, List.forIn_nil,
    pure_bind]
  rw [forIn_funcs_m (fun i q env => rfl)]
  simp only [bind, Except.bind, pure, Except.pure]
  congr 1
  simp only [kenv, fnSpace, tyNum]
  simp [names_zipIdx_m]

theorem expandChecked_m (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2)) :
    SugarExpand.expandChecked (multiLowered fs) = .ok (multiLowered fs) := by
  have hcf : ∀ L : List ((String × MFn) × Nat), (∀ x ∈ L, x.1 ∈ fs) →
      SugarExpand.check.checkFields (L.map fun (p, i) => mfnLowered i p.2 p.1) = .ok () := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons x L ih =>
      intro hx
      have h1 : SugarExpand.check.checkField (mfnLowered x.2 x.1.2 x.1.1) = .ok () := by
        simp only [SugarExpand.check.checkField, mfnLowered, (h x.1 (hx x (by simp))).check]
      simp only [List.map_cons, SugarExpand.check.checkFields]
      have ih' := ih (fun y hy => hx y (by simp [hy]))
      rw [h1]
      exact ih'
  have hmem : ∀ x ∈ fs.zipIdx, x.1 ∈ fs := fun x hx => by
    obtain ⟨h1, h2⟩ := List.mem_zipIdx' hx
    exact h2 ▸ List.getElem_mem h1
  simp only [SugarExpand.expandChecked, SugarExpand.check, multiLowered,
    SugarExpand.check.checkFields, ktypeField, SugarExpand.check.checkField, hcf _ hmem]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_map]
  have hm : List.map (SugarExpand.field ∘ fun x : (String × MFn) × Nat =>
      mfnLowered x.2 x.1.2 x.1.1) fs.zipIdx = List.map (fun x => mfnLowered x.2 x.1.2 x.1.1)
      fs.zipIdx := by
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp, mfnLowered, SugarExpand.field, (h x.1 (hmem x hx)).sugar]
  rw [hm]
  rfl

theorem labelNames_c {nf n : Nat} {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBodyC nf n body bb) : Resolve.labelNames body = [] := by
  unfold Resolve.labelNames
  rw [List.filterMap_eq_nil_iff]
  intro p hp
  have hnone : ∀ l ∈ (Target.preorderList body).filterMap (fun
      | .block l .. | .loop l .. | .if l .. | .tryTable l .. | .try l .. => some l
      | _ => none), l = none := by
    intro l hl
    rw [List.mem_filterMap] at hl
    obtain ⟨i, hi, hl⟩ := hl
    have hp := h.plain i hi
    cases i <;> simp_all [PlainNodeC] <;> split at hp <;> simp_all
  obtain ⟨l, k⟩ := p
  have := hnone l (List.fst_mem_of_mem_zipIdx hp)
  simp [this]

theorem refFuncs_c {nf n : Nat} {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBodyC nf n body bb) : Resolve.refFuncs body = [] := by
  unfold Resolve.refFuncs
  rw [List.filterMap_eq_nil_iff]
  intro i hi
  have hp := h.plain i hi
  cases i <;> simp_all [PlainNodeC]

theorem detachHints_c {nf n : Nat} {body : List Target.TInstr} {bb : List Target.BInstr}
    (h : ResolvesBodyC nf n body bb) : Target.detachHints bb = (bb, []) := by
  obtain ⟨k, hk⟩ := h.detach 0
  simp [Target.detachHints, hk]

/-- A pure loop over mapped items of `L` whose step keeps the first state component. -/
theorem forIn_fst_m {α γ δ ε : Type} (g : α → γ)
    (f : γ → List ε × δ → Id (ForInStep (List ε × δ))) :
    ∀ (L : List α), (∀ a ∈ L, ∀ s, ∃ s', f (g a) s = .yield s' ∧ s'.1 = s.1) →
      ∀ (s : List ε × δ), (forIn (m := Id) (L.map g) s f).1 = s.1
  | [], _, s => rfl
  | a :: L, hf, s => by
    obtain ⟨s', h, h1⟩ := hf a (by simp) s
    simp only [List.map_cons, List.forIn_cons, h]
    exact (forIn_fst_m g f L (fun b hb => hf b (by simp [hb])) s').trans h1

theorem declareRefs_m (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2)) :
    Resolve.declareRefs (multiLowered fs) = multiLowered fs := by
  unfold Resolve.declareRefs
  simp only [multiLowered, List.forIn_cons, ktypeField, Resolve.fieldImports, List.forIn_nil]
  rw [ite_eq_right_of_eq_false _ _ (by simp [mfnLowered])]
  simp only [pure_bind]
  generalize hR : forIn (m := Id) (List.map (fun x => mfnLowered x.2 x.1.2 x.1.1) fs.zipIdx)
    (([] : List Target.TIdx), ([] : List Target.TIdx), 0) _ = R'
  have hR1 : R'.1 = [] := by
    rw [← hR]
    refine forIn_fst_m _ _ _ (fun a ha s => ?_) _
    have hmem : a.1 ∈ fs := by
      obtain ⟨h1, h2⟩ := List.mem_zipIdx' ha
      exact h2 ▸ List.getElem_mem h1
    exact ⟨_, rfl, by simp [refFuncs_c (h a.1 hmem)]⟩
  apply Id.ext
  simp only [Id.run_bind]
  rw [show R'.run = R' from rfl, hR1]
  rfl

theorem prepared_m (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2)) :
    Resolve.prepared {} (multiLowered fs) = multiLowered fs := by
  simp only [Resolve.prepared, ↓reduceIte, declareRefs_m fs R h]

theorem explicitTypes_m (fs : List (String × MFn)) :
    Resolve.explicitTypes (kenv fs.length) (multiLowered fs).fields =
      .ok ([kgroup .i32, kgroup .i64], [(0, bft .i32), (1, bft .i64)],
        [(0, bft .i32), (1, bft .i64)]) := by
  unfold Resolve.explicitTypes
  rw [fields_eq]
  simp only [List.cons_append, List.nil_append, List.forIn_cons]
  simp only [List.forIn_map, mfnLowered, List.forIn_pure_yield_eq_foldl, List.foldl_const,
    Prod.mk.eta, iterate_fun_id]
  with_unfolding_all rfl

theorem resolveDecls_m (n : Nat) :
    ∀ (L : List ((String × MFn) × Nat)) (st : Resolve.TypeUses),
      (Resolve.resolveDecls (kenvT n) (L.map fun x => ktu x.1.2.t)).run st =
        .ok (L.map fun x => tyNum x.1.2.t, st)
  | [], st => rfl
  | x :: L, st => by
    have h1 := typeUse_ktu n x.1.2.t st
    have h2 := resolveDecls_m n L st
    simp only [Resolve.resolveDecls, StateT.run] at h1 h2 ⊢
    simp only [List.map_cons, List.mapM_cons, bind, StateT.bind, h1, Except.bind, h2, pure,
      StateT.pure, Except.pure]

theorem flatMap_m {β : Type} (fs : List (String × MFn)) (g : Target.Text.ModuleField → List β)
    (h1 : g (ktypeField .i32) = []) (h2 : g (ktypeField .i64) = [])
    (h3 : ∀ i (q : String × MFn), g (mfnLowered i q.2 q.1) = []) :
    (multiLowered fs).fields.flatMap g = [] := by
  simp only [fields_eq, List.cons_append, List.nil_append, List.flatMap_cons, h1, h2,
    List.nil_append, List.flatMap_eq_nil_iff, List.mem_map]
  rintro _ ⟨x, -, rfl⟩
  exact h3 x.2 x.1

theorem funcDecls_m (fs : List (String × MFn)) :
    Resolve.funcDecls (multiLowered fs).fields = fs.zipIdx.map fun x => ktu x.1.2.t := by
  simp only [Resolve.funcDecls, fields_eq, List.cons_append, List.nil_append,
    List.filterMap_cons, ktypeField, List.filterMap_map]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro x _
  rfl

theorem filterMap_m {β : Type} (fs : List (String × MFn))
    (g : Target.Text.ModuleField → Option β) (d : (String × MFn) × Nat → β)
    (h1 : g (ktypeField .i32) = none) (h2 : g (ktypeField .i64) = none)
    (h3 : ∀ x : (String × MFn) × Nat, g (mfnLowered x.2 x.1.2 x.1.1) = some (d x)) :
    (multiLowered fs).fields.filterMap g = fs.zipIdx.map d := by
  simp only [fields_eq, List.cons_append, List.nil_append, List.filterMap_cons, h1, h2,
    List.filterMap_map]
  exact List.filterMap_eq_map_iff_forall_eq_some.mpr fun x _ => h3 x

theorem filterMap_m_nil {β : Type} (fs : List (String × MFn))
    (g : Target.Text.ModuleField → Option β) (h1 : g (ktypeField .i32) = none)
    (h2 : g (ktypeField .i64) = none)
    (h3 : ∀ i (q : String × MFn), g (mfnLowered i q.2 q.1) = none) :
    (multiLowered fs).fields.filterMap g = [] := by
  simp only [fields_eq, List.cons_append, List.nil_append, List.filterMap_cons, h1, h2,
    List.filterMap_map]
  exact List.filterMap_eq_nil_iff.mpr fun x _ => h3 x.2 x.1

theorem forIn_fields_m {σ β : Type} (fs : List (String × MFn))
    (step : (String × MFn) × Nat → β → β)
    (f : Target.Text.ModuleField → β → StateT σ (Except String) (ForInStep β))
    (h1 : ∀ b s, f (ktypeField .i32) b s = .ok (.yield b, s))
    (h2 : ∀ b s, f (ktypeField .i64) b s = .ok (.yield b, s))
    (h3 : ∀ x ∈ fs.zipIdx, ∀ b s,
      f (mfnLowered x.2 x.1.2 x.1.1) b s = .ok (.yield (step x b), s))
    (b : β) (s : σ) :
    forIn (multiLowered fs).fields b f s = .ok (fs.zipIdx.foldl (fun b x => step x b) b, s) := by
  have key : ∀ (L : List ((String × MFn) × Nat)), (∀ x ∈ L, ∀ b s,
      f (mfnLowered x.2 x.1.2 x.1.1) b s = .ok (.yield (step x b), s)) → ∀ b s,
      forIn (L.map fun x => mfnLowered x.2 x.1.2 x.1.1) b f s =
        .ok (L.foldl (fun b x => step x b) b, s) := by
    intro L
    induction L with
    | nil => intro _ b s; rfl
    | cons x L ih =>
      intro h b s
      simp only [List.map_cons, List.forIn_cons, List.foldl_cons, bind, StateT.bind]
      rw [h x (List.mem_cons_self ..) b s]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ s
  simp only [fields_eq, List.cons_append, List.nil_append, List.forIn_cons, bind, StateT.bind]
  rw [h1 b s]
  simp only [Except.bind, StateT.bind]
  rw [h2 b s]
  exact key _ h3 b s

theorem forIn_fields_id_m {σ β : Type} (fs : List (String × MFn))
    (f : Target.Text.ModuleField → β → StateT σ (Except String) (ForInStep β))
    (h1 : ∀ b s, f (ktypeField .i32) b s = .ok (.yield b, s))
    (h2 : ∀ b s, f (ktypeField .i64) b s = .ok (.yield b, s))
    (h3 : ∀ i (q : String × MFn) b s, f (mfnLowered i q.2 q.1) b s = .ok (.yield b, s))
    (b : β) (s : σ) : forIn (multiLowered fs).fields b f s = .ok (b, s) := by
  rw [forIn_fields_m fs (fun _ b => b) f h1 h2 (fun x _ b s => h3 x.2 x.1 b s) b s, foldl_keep]

theorem findSome_m {β : Type} (fs : List (String × MFn))
    (g : Target.Text.ModuleField → Option β) (h1 : g (ktypeField .i32) = none)
    (h2 : g (ktypeField .i64) = none)
    (h3 : ∀ i (q : String × MFn), g (mfnLowered i q.2 q.1) = none) :
    (multiLowered fs).fields.findSome? g = none := by
  simp only [fields_eq, List.cons_append, List.nil_append, List.findSome?_cons, h1, h2]
  rw [List.findSome?_eq_none_iff]
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact h3 y.2 y.1

/-- The resolver's view of function `x`'s definition. -/
def mdef (x : (String × MFn) × Nat) :
    Target.TTypeUse × List (Option String × Target.TValType) × List Target.TInstr ×
      Option Target.Priority :=
  (ktu x.1.2.t, locLocals x.1.2.t x.1.2.nl, x.1.2.body, none)

/-- The body loop's state after one function. -/
def mstep {α β : Type} (R : MFn → List Target.BInstr) (k : Nat) (x : (String × MFn) × Nat)
    (b : List Target.Code × List α × List (Nat × List (Nat × String)) × List β) :
    List Target.Code × List α × List (Nat × List (Nat × String)) × List β :=
  (b.1 ++ [{ locals := List.replicate x.1.2.nl (bval x.1.2.t), body := R x.1.2 }], b.2.1,
    b.2.2.1 ++ [(k, Resolve.named (dSpace (2 + x.1.2.nl)).toArray)], b.2.2.2)

/-- The payload as the resolver builds it. -/
def mpayload (fs : List (String × MFn)) (R : MFn → List Target.BInstr) : Target.Module :=
  { types := [kgroup .i32, kgroup .i64].map Target.RecType.eraseNames
    functions := fs.zipIdx.map fun x => tyNum x.1.2.t
    exports := (fs.zipIdx.foldl (fun b x => expStepM x b) ([], [])).1
    code := (fs.zipIdx.zipIdx.foldl (fun b p => mstep (α := Nat × Target.CodeMetadata)
      (β := Nat × List (Nat × String)) R p.2 p.1 b) ([], [], [], [])).1 }
where
  /-- The export loop's state after one function. -/
  expStepM (x : (String × MFn) × Nat)
      (b : List Target.Export × List (Target.ExternKind × Nat)) :
      List Target.Export × List (Target.ExternKind × Nat) :=
    (b.1 ++ [{ name := x.1.1, kind := .func, index := Resolve.count b.2 .func }],
      Resolve.bump b.2 .func)

/-- The resolver's full output, before the closed forms of its maps. -/
def mout (fs : List (String × MFn)) (R : MFn → List Target.BInstr) : Target.Output :=
  { payload := mpayload fs R
    metadata := { names :=
      { functions := Resolve.named (fnSpace fs.length)
        locals := fs.zipIdx.zipIdx.map fun p =>
          (p.2, Resolve.named (dSpace (2 + p.1.1.2.nl)).toArray)
        types := Resolve.named #[some (Convert.typeName 0), some (Convert.typeName 1)] } } }

theorem foldl_mstep_meta {α β : Type} (R : MFn → List Target.BInstr) :
    ∀ (L : List ((String × MFn) × Nat)) (k : Nat)
    (b : List Target.Code × List α × List (Nat × List (Nat × String)) × List β),
    ((L.zipIdx k).foldl (fun b p => mstep R p.2 p.1 b) b).2 =
      (b.2.1, b.2.2.1 ++ (L.zipIdx k).map (fun p =>
        (p.2, Resolve.named (dSpace (2 + p.1.1.2.nl)).toArray)), b.2.2.2)
  | [], k, b => by simp
  | x :: L, k, b => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [foldl_mstep_meta R L (k + 1)]
    simp [mstep]

theorem foldl_fields_m {β : Type} (fs : List (String × MFn))
    (f : β → Target.Text.ModuleField → β) (h1 : ∀ b, f b (ktypeField .i32) = b)
    (h2 : ∀ b, f b (ktypeField .i64) = b)
    (h3 : ∀ b i (q : String × MFn), f b (mfnLowered i q.2 q.1) = b)
    (b : β) : (multiLowered fs).fields.foldl f b = b := by
  rw [fields_eq, List.cons_append, List.cons_append, List.nil_append, List.foldl_cons,
    List.foldl_cons, h1, h2, List.foldl_map]
  exact (List.foldl_ext _ _ _ (fun b x _ => h3 b x.2 x.1)).trans (foldl_keep _ _)

theorem any_fields_m (fs : List (String × MFn)) (g : Target.Text.ModuleField → Bool)
    (h1 : g (ktypeField .i32) = false) (h2 : g (ktypeField .i64) = false)
    (h3 : ∀ i (q : String × MFn), g (mfnLowered i q.2 q.1) = false) :
    (multiLowered fs).fields.any g = false := by
  rw [fields_eq, List.any_append, List.any_map]
  simp [h1, h2, h3]

theorem module_out (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2)) :
    Resolve.module_ {} (multiLowered fs) = .ok (mout fs R) := by
  unfold Resolve.module_
  simp only [expandChecked_m fs R h, prepared_m fs R h, spaces_m, bind, Except.bind,
    explicitTypes_m]
  rw [flatMap_m fs _ rfl rfl (fun _ _ => rfl)]
  simp only [List.mapM_nil, funcDecls_m, StateT.run_pure]
  simp only [pure, Except.pure]
  erw [resolveDecls_m]
  simp only []
  rw [filterMap_m fs _ mdef rfl rfl (fun x => rfl)]
  simp only [StateT.run, StateT.bind]
  rw [forIn_step mdef
    (mstep (α := Nat × Target.CodeMetadata) (β := Nat × List (Nat × String)) R)
    _ fs.zipIdx ?hf 0
    ([], [], [], []) _ ?hlen]
  case hlen => simp
  case hf =>
    intro x hx k b s
    obtain ⟨⟨name, ⟨t, nl, body⟩⟩, i⟩ := x
    have hmem : (name, (⟨t, nl, body⟩ : MFn)) ∈ fs := by
      obtain ⟨h1, h2⟩ := List.mem_zipIdx' hx
      exact h2 ▸ List.getElem_mem h1
    have hb := h _ hmem
    simp only at hb
    simp only [mdef, ktu, StateT.run, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      Resolve.lift, StateT.lift, pure, Except.pure, bind, Except.bind]
    have hl : (List.replicate 0 none ++
        List.map (fun p : Option String × Target.TValType => p.1)
          [(some (Convert.localName 0), tval t), (some (Convert.localName 1), tval t)] ++
        List.map (fun p => p.1) (locLocals t nl)) = dSpace (2 + nl) := by
      rw [← lsp_loc t nl]; rfl
    simp only [hl, mapM_valType _ t (locLocals t nl) (locLocals_ty t nl), locLocals_length]
    have hr := hb.resolve { kenvT fs.length with locals := (dSpace (2 + nl)).toArray } [] s rfl rfl
    simp only [StateT.run] at hr
    erw [hr]
    simp only [detachHints_c hb, labelNames_c hb, named_d, List.isEmpty_nil, Option.isNone_none,
      Bool.and_self, ↓reduceIte, Bool.false_eq_true, List.filter_nil, List.length_nil,
      Nat.zero_add]
    rfl
  simp only [bind, Except.bind]
  rw [filterMap_m_nil fs _ ?t1 ?t2 ?t3]
  case t1 => rfl
  case t2 => rfl
  case t3 => intro _ _; rfl
  simp only [List.mapM_nil, pure, StateT.pure]
  rw [filterMap_m_nil fs _ ?g1 ?g2 ?g3]
  case g1 => rfl
  case g2 => rfl
  case g3 => intro _ _; rfl
  simp only [List.mapM_nil, pure, StateT.pure, Except.pure]
  rw [forIn_fields_m fs mpayload.expStepM _ ?e1 ?e2 ?e3]
  case e1 => intro b s; rfl
  case e2 => intro b s; rfl
  case e3 => intro x _ b s; rfl
  simp only []
  rw [findSome_m fs _ ?s1 ?s2 ?s3]
  case s1 => rfl
  case s2 => rfl
  case s3 => intro _ _; rfl
  simp only [StateT.bind, pure, StateT.pure, Except.pure, bind, Except.bind]
  rw [forIn_fields_id_m fs _ ?l1 ?l2 ?l3]
  case l1 => intro b s; rfl
  case l2 => intro b s; rfl
  case l3 => intro _ _ b s; rfl
  simp only []
  rw [forIn_fields_id_m fs _ ?d1 ?d2 ?d3]
  case d1 => intro b s; rfl
  case d2 => intro b s; rfl
  case d3 => intro _ _ b s; rfl
  simp only []
  rw [filterMap_m_nil fs _ ?a1 ?a2 ?a3]
  case a1 => rfl
  case a2 => rfl
  case a3 => intro _ _; rfl
  simp only [List.mapM_nil, pure, StateT.pure, Except.pure]
  rw [filterMap_m_nil fs _ ?m1 ?m2 ?m3]
  case m1 => rfl
  case m2 => rfl
  case m3 => intro _ _; rfl
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure]
  rw [foldl_fields_m fs _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl),
    any_fields_m fs _ rfl rfl (fun _ _ => rfl)]
  have hm := foldl_mstep_meta (α := Nat × Target.CodeMetadata) (β := Nat × List (Nat × String)) R
    fs.zipIdx 0 ([], [], [], [])
  simp only [Prod.ext_iff] at hm
  simp only [hm.1, hm.2.1, hm.2.2, List.nil_append]
  rfl

theorem module_m (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2)) :
    (Resolve.module_ {} (multiLowered fs)).map (·.payload) = .ok (mpayload fs R) := by
  rw [module_out fs R h]; rfl

/-! ## Closed forms -/

theorem foldl_expStepM : ∀ (L : List (String × MFn)) (k : Nat) (E : List Target.Export),
    (L.zipIdx k).foldl (fun b x => mpayload.expStepM x b) (E, cnt k) =
      (E ++ (L.zipIdx k).map fun x => { name := x.1.1, kind := .func, index := x.2 },
        cnt (k + L.length))
  | [], k, E => by simp
  | p :: L, k, E => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [show mpayload.expStepM (p, k) (E, cnt k) =
      (E ++ [{ name := p.1, kind := .func, index := k }], cnt (k + 1)) by
        simp only [mpayload.expStepM, count_cnt, bump_cnt], foldl_expStepM L (k + 1)]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem foldl_mstep {α β : Type} (R : MFn → List Target.BInstr) :
    ∀ (L : List ((String × MFn) × Nat)) (k : Nat)
    (b : List Target.Code × List α × List (Nat × List (Nat × String)) × List β),
    ((L.zipIdx k).foldl (fun b p => mstep R p.2 p.1 b) b).1 =
      b.1 ++ L.map fun x => { locals := List.replicate x.1.2.nl (bval x.1.2.t), body := R x.1.2 }
  | [], k, b => by simp
  | x :: L, k, b => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [foldl_mstep R L (k + 1)]
    simp [mstep]

theorem zipIdx_map_fst' {α β : Type} (f : α → β) (l : List α) :
    l.zipIdx.map (fun x => f x.1) = l.map f := by
  rw [show (fun x : α × Nat => f x.1) = f ∘ (·.1) from rfl, ← List.map_map,
    List.zipIdx_map_fst]

theorem mpayload_eq (fs : List (String × MFn)) (R : MFn → List Target.BInstr) :
    mpayload fs R = multiPayload fs R := by
  have he := foldl_expStepM fs 0 []
  have hc := foldl_mstep (α := Nat × Target.CodeMetadata) (β := Nat × List (Nat × String)) R
    fs.zipIdx 0 ([], [], [], [])
  unfold mpayload multiPayload
  rw [show (([] : List Target.Export), ([] : List (Target.ExternKind × Nat))) = ([], cnt 0)
    from rfl, he, hc]
  simp only [List.nil_append]
  rw [zipIdx_map_fst' (fun p : String × MFn => tyNum p.2.t),
    zipIdx_map_fst' (fun p : String × MFn =>
      ({ locals := List.replicate p.2.nl (bval p.2.t), body := R p.2 } : Target.Code))]
  congr 1
  with_unfolding_all rfl

/-- **The resolver payload** of `multiLowered fs`. -/
theorem module_multi (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2)) :
    (Resolve.module_ {} (multiLowered fs)).map (·.payload) = .ok (multiPayload fs R) := by
  rw [module_m fs R h, mpayload_eq]

/-! ## Bridge -/

theorem toCoreFuncs_m (R : MFn → List Target.BInstr) (C : MFn → List Instr) :
    ∀ L : List (String × MFn), (∀ p ∈ L, Bridge.toCoreInstrs (R p.2) = .ok (C p.2)) →
      Bridge.toCoreFuncs (L.map fun p => tyNum p.2.t)
          (L.map fun p => { locals := List.replicate p.2.nl (bval p.2.t), body := R p.2 }) =
        .ok (L.map fun p => mfnFunc p.2 (C p.2))
  | [], _ => rfl
  | (name, f) :: L, h => by
    have hc := h _ (List.mem_cons_self ..)
    have ih := toCoreFuncs_m R C L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only at hc
    simp only [List.map_cons, Bridge.toCoreFuncs, toCoreIdx_tyNum, mapRes_replicate, hc, ih,
      bind, Except.bind]
    rfl

theorem types_m : Bridge.mapRes Bridge.toCoreRec [mgroup .i32, mgroup .i64] =
    .ok [⟨[binSubType .i32]⟩, ⟨[binSubType .i64]⟩] := by
  with_unfolding_all rfl

/-- **Bridge** maps the payload to the Core module, under the function-count bound. -/
theorem toCoreModule_m (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (C : MFn → List Instr) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, Bridge.toCoreInstrs (R p.2) = .ok (C p.2)) :
    Bridge.toCoreModule (multiPayload fs R) = .ok (multiMod fs C, { tableInit := [] }) := by
  have hf := toCoreFuncs_m R C fs hc
  have he := toCoreExports_ktrees (fs.map fun p => (p.1, (⟨.i32, .param 0⟩ : KFn))).zipIdx
    (fun x hx => by have := (List.mem_zipIdx' hx).1; simp at this; omega)
  have he' : Bridge.mapRes Bridge.toCoreExport
      (fs.zipIdx.map fun x => ({ name := x.1.1, kind := .func, index := x.2 } : Target.Export)) =
      .ok (fs.zipIdx.map fun x => ⟨x.1.1, .func (fidx x.2)⟩) := by
    have hz : (fs.map fun p => (p.1, (⟨.i32, .param 0⟩ : KFn))).zipIdx =
        fs.zipIdx.map fun x => ((x.1.1, (⟨.i32, .param 0⟩ : KFn)), x.2) := by
      rw [List.zipIdx_map]; rfl
    rw [hz, List.map_map, List.map_map] at he
    exact he
  unfold Bridge.toCoreModule
  simp only [multiPayload, types_m, hf, he', bind, Except.bind]
  rfl

/-- **Resolver and Bridge**: the lowered multi-function module reaches its Core module. -/
theorem resolveToCore_multi (fs : List (String × MFn)) (R : MFn → List Target.BInstr)
    (C : MFn → List Instr) (hlen : fs.length ≤ 2 ^ 32)
    (h : ∀ p ∈ fs, ResolvesBodyC fs.length (2 + p.2.nl) p.2.body (R p.2))
    (hc : ∀ p ∈ fs, Bridge.toCoreInstrs (R p.2) = .ok (C p.2)) :
    resolveToCore (multiLowered fs) = .ok (multiMod fs C) := by
  have hm := module_multi fs R h
  have hb := toCoreModule_m fs R C hlen hc
  unfold resolveToCore
  cases hr : Resolve.module_ {} (multiLowered fs) with
  | error err => rw [hr] at hm; cases hm
  | ok o =>
    rw [hr] at hm
    have hp : o.payload = multiPayload fs R := by simpa [Except.map] using hm
    simp only [bind, Except.bind, hp, hb]
    rfl

/-! ## Uniqueness of the resolved body -/

theorem unique {nf n : Nat} {body : List Target.TInstr} {bb₁ bb₂ : List Target.BInstr}
    (h₁ : ResolvesBodyC nf n body bb₁) (h₂ : ResolvesBodyC nf n body bb₂) :
    bb₁ = bb₂ := by
  have e₁ := h₁.resolve { locals := (dSpace n).toArray, funcs := fnSpace nf } [] default rfl rfl
  have e₂ := h₂.resolve { locals := (dSpace n).toArray, funcs := fnSpace nf } [] default rfl rfl
  rw [e₁] at e₂
  cases e₂
  rfl

/-! ## Instance: `KTree` functions -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeResolve in
theorem ktree {t : IntType} {nf n : Nat} (hn : 2 ≤ n) :
    ∀ c : KTree t, c.callsBelow nf = true → ResolvesBodyC nf n c.tcode (kbcode c)
  | .param k, _ => ofL (LocShellResolveP.localGet (by omega))
  | .lit b, _ => const (const_tconst t b)
  | .bin o a b, hc => by
    simp only [KTree.callsBelow, Bool.and_eq_true] at hc
    exact append (append (ktree hn a hc.1) (ktree hn b hc.2)) (ofL (LocShellResolveP.binOp n t o))
  | .call j a b, hc => by
    simp only [KTree.callsBelow, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact append (append (ktree hn a hc.1.2) (ktree hn b hc.2)) (call hc.1.1)

theorem ktreesLowered_eq (fs : List (String × KFn)) :
    ktreesLowered fs = multiLowered (fs.map fun p => (p.1, kmfn p.2)) := by
  simp only [ktreesLowered, multiLowered, List.zipIdx_map, List.map_map]
  rfl

/-- The resolved body of an entry, where one exists (it is unique, by `unique`). -/
noncomputable def resolvedOf (nf : Nat) (f : MFn) : List Target.BInstr :=
  open Classical in
  if h : ∃ bb, ResolvesBodyC nf (2 + f.nl) f.body bb then h.choose else []

theorem resolvedOf_eq {nf : Nat} {f : MFn} {bb : List Target.BInstr}
    (h : ResolvesBodyC nf (2 + f.nl) f.body bb) : resolvedOf nf f = bb := by
  have he : ∃ bb, ResolvesBodyC nf (2 + f.nl) f.body bb := ⟨bb, h⟩
  simp only [resolvedOf, he, dite_true]
  exact unique he.choose_spec h

/-- **`KTree` instance**: `resolveToCore_ktrees` again, through `resolveToCore_multi`. -/
theorem resolveToCore_ktrees_multi (fs : List (String × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    resolveToCore (ktreesLowered fs) = .ok (ktreesMod fs) := by
  let R := resolvedOf fs.length
  let C : MFn → List Instr := fun f => match Bridge.toCoreInstrs (R f) with
    | .ok c => c
    | .error _ => []
  have hR : ∀ p ∈ fs, R (kmfn p.2) = kbcode p.2.2 := fun p hp =>
    resolvedOf_eq (ktree (by simp [kmfn]) p.2.2 (hc p hp))
  have hC : ∀ p ∈ fs, C (kmfn p.2) = p.2.2.code := fun p hp => by
    simp only [C, hR p hp, toCore_kbcode hlen p.2.2 (hc p hp)]
  rw [ktreesLowered_eq]
  rw [resolveToCore_multi _ R C (by simpa using hlen)]
  · congr 1
    simp only [multiMod, ktreesMod, List.map_map, List.zipIdx_map]
    congr 1
    · refine List.map_congr_left fun p hp => ?_
      simp only [Function.comp, mfnFunc, kfnFunc, hC p hp]
      rfl
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simp only [List.length_map]
    rw [hR q hq]
    exact ktree (by simp [kmfn]) q.2.2 (hc q hq)
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simp only [C, hR q hq, toCore_kbcode hlen q.2.2 (hc q hq)]

/-! ## Core closure: constants and calls -/

open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeResolve in
theorem toCore_const (t : IntType) (b : BitVec t.width) :
    Bridge.toCoreInstrs [.const (bconst t b)] = .ok [.intConst t b] := by
  cases t
  · exact toCore_const_i32 b
  · exact toCore_const_i64 b

theorem toCore_call {j : Nat} (hj : j < 2 ^ 32) :
    Bridge.toCoreInstrs [.call j] = .ok [.call ⟨Convert.idx j⟩] := by
  simp only [Bridge.toCoreInstrs, KTreesResolve.toCoreInstr_call hj]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MultiFnResolveP
