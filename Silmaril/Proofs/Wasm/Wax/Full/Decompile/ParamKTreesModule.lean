module

public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesSpaces
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamKTreesLex
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms

@[expose] public section

/-! # Proofs: production `Resolve.module_` and `Bridge.toCoreModule` on `ktreesLowered fs`

Production `Resolve.module_ {}` is followed stage by stage on the lowered module. Each stage
is a separate equation:

* `SugarExpand.expandChecked` (`KTreesSpaces`) and `declareRefs_ktrees`. No body has a `ref.func`,
  so nothing is declared.
* `spaces` (`KTreesSpaces`) and `explicitTypes_ktrees`: the two type groups, independent of `fs`.
* `resolveDecls_ktrees`: function `i`'s type use `($t_k, sig)` resolves to its width's index. The
  inline signature matches the indexed type (`typeUse_ktu`).
* The body loop (`forIn_step`, `kstep`): each body is `KTreesSpaces.resolve_ktcode` under locals
  `[x_0, x_1]`, with no hints and no labels.
* The field loops (`forIn_fields`, `forIn_fields_id`): exports (`expStep`, closed form
  `exports_kpayload`), element and data segments. The filter-maps (`filterMap_ktrees_nil`) give
  tables, memories, globals and tags, all empty.

`module_ktrees` gives the payload `kpayload fs`. `bridge_ktrees` maps it to `ktreesMod fs`, and
`resolveToCore_ktrees` composes the two. `pipeline_ktrees_of` is the production
`RoundTrip.pipeline` under `Task.lowerKTrees`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesModule

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeResolve
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeResolve
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesSpaces

/-- A pure loop over mapped items whose step keeps the first state component. -/
theorem forIn_fst {α γ δ ε : Type} (g : α → γ) (f : γ → List ε × δ → Id (ForInStep (List ε × δ)))
    (hf : ∀ a s, ∃ s', f (g a) s = .yield s' ∧ s'.1 = s.1) :
    ∀ (L : List α) (s : List ε × δ), (forIn (m := Id) (L.map g) s f).1 = s.1
  | [], s => rfl
  | a :: L, s => by
    obtain ⟨s', h, h1⟩ := hf a s
    simp only [List.map_cons, List.forIn_cons, h]
    exact (forIn_fst g f hf L s').trans h1

theorem declareRefs_ktrees (fs : List (String × KFn)) :
    Resolve.declareRefs (ktreesLowered fs) = ktreesLowered fs := by
  unfold Resolve.declareRefs
  simp only [ktreesLowered, List.forIn_cons, ktypeField, Resolve.fieldImports, List.forIn_nil]
  rw [ite_eq_right_of_eq_false _ _ (by simp [kfnLowered])]
  simp only [pure_bind]
  generalize hR : forIn (m := Id) (List.map (fun x => kfnLowered x.2 x.1.2 x.1.1) fs.zipIdx)
    (([] : List Target.TIdx), ([] : List Target.TIdx), 0) _ = R
  have hR1 : R.1 = [] := by
    rw [← hR]
    refine forIn_fst _ _ (fun a s => ?_) _ _
    exact ⟨_, rfl, by simp [refFuncs_ktcode]⟩
  apply Id.ext
  simp only [Id.run_bind]
  rw [show R.run = R from rfl, hR1]
  rfl

theorem prepared_ktrees (fs : List (String × KFn)) :
    Resolve.prepared {} (ktreesLowered fs) = ktreesLowered fs := by
  simp only [Resolve.prepared, ↓reduceIte, declareRefs_ktrees]

/-! ## Explicit types -/

/-- The resolved value type of a width. -/
def bv : Silmaril.Wasm.IntType → Target.BValType
  | .i32 => .i32
  | .i64 => .i64

/-- The resolved function type `(T, T) → T`. -/
def bft (t : Silmaril.Wasm.IntType) : Target.BFuncType :=
  { params := #[(none, bv t), (none, bv t)], results := #[bv t] }

/-- The resolved type group of a width. -/
def kgroup (t : Silmaril.Wasm.IntType) : Target.BRecType :=
  #[(none,
    { typ := .func (bft t), supertype := none, final := true, descriptor := none,
      describes := none })]

theorem fields_eq (fs : List (String × KFn)) :
    (ktreesLowered fs).fields =
      [ktypeField .i32, ktypeField .i64] ++ fs.zipIdx.map fun (p, i) => kfnLowered i p.2 p.1 :=
  rfl

theorem iterate_fun_id {α : Type} (n : Nat) (b : α) : (fun b => b)^[n] b = b := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Function.iterate_succ] using ih

theorem explicitTypes_ktrees (fs : List (String × KFn)) :
    Resolve.explicitTypes (kenv fs.length) (ktreesLowered fs).fields =
      .ok ([kgroup .i32, kgroup .i64], [(0, bft .i32), (1, bft .i64)],
        [(0, bft .i32), (1, bft .i64)]) := by
  unfold Resolve.explicitTypes
  rw [fields_eq]
  simp only [List.cons_append, List.nil_append, List.forIn_cons]
  simp only [List.forIn_map, kfnLowered, List.forIn_pure_yield_eq_foldl, List.foldl_const,
    Prod.mk.eta, iterate_fun_id]
  with_unfolding_all rfl

/-! ## Type uses -/

/-- The environment after the explicit types. -/
abbrev kenvT (n : Nat) : Resolve.Env :=
  { kenv n with funcTypes := [(0, bft .i32), (1, bft .i64)] }

/-- The type use of a function of width `t`. -/
def ktu (t : Silmaril.Wasm.IntType) : Target.TTypeUse :=
  (some (.id (Convert.typeName (tyNum t))), some { params := #[(some (Convert.localName 0),
    tval t), (some (Convert.localName 1), tval t)], results := #[tval t] })

theorem typeUse_ktu (n : Nat) (t : Silmaril.Wasm.IntType) (st : Resolve.TypeUses) :
    (Resolve.typeUse (kenvT n) (ktu t)).run st = .ok (tyNum t, st) := by
  have hn : (kenvT n).types.resolve "type" (.id (Convert.typeName (tyNum t))) = .ok (tyNum t) := by
    simp only [kenv, Resolve.Space.resolve, KTreesLex.typeName_zero,
      KTreesLex.typeName_one]
    cases t <;> simp [tyNum, KTreesLex.typeName_zero, KTreesLex.typeName_one] <;> rfl
  have hf : Resolve.funcType (kenvT n) (ktu t).2.get! = .ok (bft t) := by
    cases t <;> with_unfolding_all rfl
  unfold Resolve.typeUse
  simp only [ktu, Option.get!_some] at hf ⊢
  simp only [Resolve.typeUse.liftM, StateT.run, bind, StateT.bind, StateT.lift, hn, hf,
    Except.bind, pure, Except.pure]
  cases t <;> with_unfolding_all rfl

theorem resolveDecls_ktrees (n : Nat) :
    ∀ (L : List ((String × KFn) × Nat)) (st : Resolve.TypeUses),
      (Resolve.resolveDecls (kenvT n) (L.map fun x => ktu x.1.2.1)).run st =
        .ok (L.map fun x => tyNum x.1.2.1, st)
  | [], st => rfl
  | x :: L, st => by
    have h1 := typeUse_ktu n x.1.2.1 st
    have h2 := resolveDecls_ktrees n L st
    simp only [Resolve.resolveDecls, StateT.run] at h1 h2 ⊢
    simp only [List.map_cons, List.mapM_cons, bind, StateT.bind, h1, Except.bind, h2, pure,
      StateT.pure, Except.pure]

/-- Any list map that is empty on the two type fields and on every function field. -/
theorem flatMap_ktrees {β : Type} (fs : List (String × KFn)) (g : Target.Text.ModuleField → List β)
    (h1 : g (ktypeField .i32) = []) (h2 : g (ktypeField .i64) = [])
    (h3 : ∀ i (q : String × KFn), g (kfnLowered i q.2 q.1) = []) :
    (ktreesLowered fs).fields.flatMap g = [] := by
  simp only [fields_eq, List.cons_append, List.nil_append, List.flatMap_cons, h1, h2,
    List.nil_append, List.flatMap_eq_nil_iff, List.mem_map]
  rintro _ ⟨x, -, rfl⟩
  exact h3 x.2 x.1

theorem funcDecls_ktrees (fs : List (String × KFn)) :
    Resolve.funcDecls (ktreesLowered fs).fields = fs.zipIdx.map fun x => ktu x.1.2.1 := by
  simp only [Resolve.funcDecls, fields_eq, List.cons_append, List.nil_append,
    List.filterMap_cons, ktypeField, List.filterMap_map]
  apply List.filterMap_eq_map_iff_forall_eq_some.mpr
  intro x _
  rfl

/-- Any filter-map that drops the two type fields and maps each function field by `d`. -/
theorem filterMap_ktrees {β : Type} (fs : List (String × KFn))
    (g : Target.Text.ModuleField → Option β) (d : (String × KFn) × Nat → β)
    (h1 : g (ktypeField .i32) = none) (h2 : g (ktypeField .i64) = none)
    (h3 : ∀ x : (String × KFn) × Nat, g (kfnLowered x.2 x.1.2 x.1.1) = some (d x)) :
    (ktreesLowered fs).fields.filterMap g = fs.zipIdx.map d := by
  simp only [fields_eq, List.cons_append, List.nil_append, List.filterMap_cons, h1, h2,
    List.filterMap_map]
  exact List.filterMap_eq_map_iff_forall_eq_some.mpr fun x _ => h3 x

/-- A state-monad loop over indexed items, stepping by `step` on every item of `L`. -/
theorem forIn_step {σ β δ ε : Type} (d : δ → ε) (step : Nat → δ → β → β)
    (f : ε × Nat → β → StateT σ (Except String) (ForInStep β)) (L : List δ)
    (hf : ∀ x ∈ L, ∀ k b s, (f (d x, k) b).run s = .ok (.yield (step k x b), s)) :
    ∀ (k : Nat) (b : β) (s : σ), ((L.map d).zipIdx k).length = L.length →
      forIn ((L.map d).zipIdx k) b f s =
        .ok ((L.zipIdx k).foldl (fun b p => step p.2 p.1 b) b, s) := by
  induction L with
  | nil => intro k b s _; rfl
  | cons x L ih =>
    intro k b s _
    simp only [List.map_cons, List.zipIdx_cons, List.forIn_cons, List.foldl_cons]
    simp only [StateT.run] at hf
    simp only [bind, StateT.bind]
    rw [hf x (List.mem_cons_self ..) k b s]
    simp only [Except.bind]
    exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) (k + 1) _ s (by simp)

theorem resolve_ktcode' {t : Silmaril.Wasm.IntType} (env : Resolve.Env)
    (hl : env.locals = #[some "x_0", some "x_1"]) {n : Nat} (hf : env.funcs = fnSpace n)
    (c : KTree t) (hc : c.callsBelow n = true) (st : Resolve.TypeUses) :
    Resolve.instrs env [] c.tcode st = .ok (kbcode c, st) :=
  resolve_ktcode env hl hf c hc st

/-- The resolver's view of function `x`'s definition: type use, locals, body and priority. -/
def kdef (x : (String × KFn) × Nat) :
    Target.TTypeUse × List (Option String × Target.TValType) × List Target.TInstr ×
      Option Target.Priority :=
  (ktu x.1.2.1, [], x.1.2.2.tcode, none)

/-- The body loop's state after one function. -/
def kstep {α β : Type} (k : Nat) (x : (String × KFn) × Nat)
    (b : List Target.Code × List α × List (Nat × List (Nat × String)) × List β) :
    List Target.Code × List α × List (Nat × List (Nat × String)) × List β :=
  (b.1 ++ [{ locals := [], body := kbcode x.1.2.2 }], b.2.1,
    b.2.2.1 ++ [(k, [(0, Convert.localName 0), (1, Convert.localName 1)])], b.2.2.2)

/-- A filter-map that drops every field of the module. -/
theorem filterMap_ktrees_nil {β : Type} (fs : List (String × KFn))
    (g : Target.Text.ModuleField → Option β) (h1 : g (ktypeField .i32) = none)
    (h2 : g (ktypeField .i64) = none)
    (h3 : ∀ i (q : String × KFn), g (kfnLowered i q.2 q.1) = none) :
    (ktreesLowered fs).fields.filterMap g = [] := by
  simp only [fields_eq, List.cons_append, List.nil_append, List.filterMap_cons, h1, h2,
    List.filterMap_map]
  exact List.filterMap_eq_nil_iff.mpr fun x _ => h3 x.2 x.1

/-- A state-monad loop over the module's fields that is the identity on the type fields and
steps by `step` on every function field. -/
theorem forIn_fields {σ β : Type} (fs : List (String × KFn)) (step : (String × KFn) × Nat → β → β)
    (f : Target.Text.ModuleField → β → StateT σ (Except String) (ForInStep β))
    (h1 : ∀ b s, f (ktypeField .i32) b s = .ok (.yield b, s))
    (h2 : ∀ b s, f (ktypeField .i64) b s = .ok (.yield b, s))
    (h3 : ∀ x ∈ fs.zipIdx, ∀ b s, f (kfnLowered x.2 x.1.2 x.1.1) b s = .ok (.yield (step x b), s))
    (b : β) (s : σ) :
    forIn (ktreesLowered fs).fields b f s = .ok (fs.zipIdx.foldl (fun b x => step x b) b, s) := by
  have key : ∀ (L : List ((String × KFn) × Nat)), (∀ x ∈ L, ∀ b s,
      f (kfnLowered x.2 x.1.2 x.1.1) b s = .ok (.yield (step x b), s)) → ∀ b s,
      forIn (L.map fun x => kfnLowered x.2 x.1.2 x.1.1) b f s =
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

theorem foldl_keep {α β : Type} : ∀ (L : List α) (b : β), L.foldl (fun b _ => b) b = b
  | [], _ => rfl
  | _ :: L, b => foldl_keep L b

/-- A state-monad loop over the module's fields that is the identity on every field. -/
theorem forIn_fields_id {σ β : Type} (fs : List (String × KFn))
    (f : Target.Text.ModuleField → β → StateT σ (Except String) (ForInStep β))
    (h1 : ∀ b s, f (ktypeField .i32) b s = .ok (.yield b, s))
    (h2 : ∀ b s, f (ktypeField .i64) b s = .ok (.yield b, s))
    (h3 : ∀ i (q : String × KFn) b s, f (kfnLowered i q.2 q.1) b s = .ok (.yield b, s))
    (b : β) (s : σ) : forIn (ktreesLowered fs).fields b f s = .ok (b, s) := by
  rw [forIn_fields fs (fun _ b => b) f h1 h2 (fun x _ b s => h3 x.2 x.1 b s) b s, foldl_keep]

theorem findSome_ktrees {β : Type} (fs : List (String × KFn))
    (g : Target.Text.ModuleField → Option β) (h1 : g (ktypeField .i32) = none)
    (h2 : g (ktypeField .i64) = none)
    (h3 : ∀ i (q : String × KFn), g (kfnLowered i q.2 q.1) = none) :
    (ktreesLowered fs).fields.findSome? g = none := by
  simp only [fields_eq, List.cons_append, List.nil_append, List.findSome?_cons, h1, h2]
  rw [List.findSome?_eq_none_iff]
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact h3 y.2 y.1

/-- The export loop's state after one function. -/
def expStep (x : (String × KFn) × Nat) (b : List Target.Export × List (Target.ExternKind × Nat)) :
    List Target.Export × List (Target.ExternKind × Nat) :=
  (b.1 ++ [{ name := x.1.1, kind := .func, index := Resolve.count b.2 .func }],
    Resolve.bump b.2 .func)

/-- The resolver payload of `ktreesLowered fs`. -/
def kpayload (fs : List (String × KFn)) : Target.Module :=
  { types := [kgroup .i32, kgroup .i64].map Target.RecType.eraseNames
    functions := fs.zipIdx.map fun x => tyNum x.1.2.1
    exports := (fs.zipIdx.foldl (fun b x => expStep x b) ([], [])).1
    code := (fs.zipIdx.zipIdx.foldl (fun b p => kstep (α := Nat × Target.CodeMetadata)
      (β := Nat × List (Nat × String)) p.2 p.1 b) ([], [], [], [])).1 }

/-- **The resolver payload** of `ktreesLowered fs`, when every call target exists. -/
theorem module_ktrees (fs : List (String × KFn))
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    (Resolve.module_ {} (ktreesLowered fs)).map (·.payload) = .ok (kpayload fs) := by
  unfold Resolve.module_
  simp only [expandChecked_ktrees, prepared_ktrees, spaces_ktrees, bind, Except.bind,
    explicitTypes_ktrees]
  rw [flatMap_ktrees fs _ rfl rfl (fun _ _ => rfl)]
  simp only [List.mapM_nil, funcDecls_ktrees, StateT.run_pure]
  simp only [pure, Except.pure]
  erw [resolveDecls_ktrees]
  simp only []
  rw [filterMap_ktrees fs _ kdef rfl rfl (fun x => rfl)]
  simp only [StateT.run, StateT.bind]
  rw [forIn_step kdef (kstep (α := Nat × Target.CodeMetadata) (β := Nat × List (Nat × String)))
    _ fs.zipIdx ?hf 0
    ([], [], [], []) _ ?hlen]
  case hlen => simp
  case hf =>
    intro x hx k b s
    obtain ⟨⟨name, ⟨t, c⟩⟩, i⟩ := x
    simp only [kdef, ktu, StateT.run, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      Resolve.lift, StateT.lift, List.mapM_nil, pure, Except.pure, bind,
      Except.bind, localName_zero, localName_one]
    have hcb : c.callsBelow fs.length = true := by
      obtain ⟨h1, h2⟩ := List.mem_zipIdx' hx
      exact hc _ (h2 ▸ List.getElem_mem h1)
    rw [resolve_ktcode' _ ?hl ?hf c hcb s]
    case hl => simp
    case hf => rfl
    simp only [detachHints_kbcode, labelNames_ktcode]
    simp only [List.isEmpty_nil, Option.isNone_none, Bool.and_self, ↓reduceIte,
      List.replicate_zero, List.nil_append, List.map_cons, List.map_nil, List.append_nil,
      List.filter_nil, List.length_nil, Nat.zero_add]
    have hnamed : Resolve.named [some "x_0", some "x_1"].toArray = [(0, "x_0"), (1, "x_1")] := rfl
    simp only [hnamed, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, kstep, localName_zero,
      localName_one]
    rfl
  simp only [bind, Except.bind]
  rw [filterMap_ktrees_nil fs _ ?t1 ?t2 ?t3]
  case t1 => rfl
  case t2 => rfl
  case t3 => intro _ _; rfl
  simp only [List.mapM_nil, pure, StateT.pure]
  rw [filterMap_ktrees_nil fs _ ?g1 ?g2 ?g3]
  case g1 => rfl
  case g2 => rfl
  case g3 => intro _ _; rfl
  simp only [List.mapM_nil, pure, StateT.pure, Except.pure]
  rw [forIn_fields fs expStep _ ?e1 ?e2 ?e3]
  case e1 => intro b s; rfl
  case e2 => intro b s; rfl
  case e3 => intro x _ b s; rfl
  simp only []
  rw [findSome_ktrees fs _ ?s1 ?s2 ?s3]
  case s1 => rfl
  case s2 => rfl
  case s3 => intro _ _; rfl
  simp only [StateT.bind, pure, StateT.pure, Except.pure, bind, Except.bind]
  rw [forIn_fields_id fs _ ?l1 ?l2 ?l3]
  case l1 => intro b s; rfl
  case l2 => intro b s; rfl
  case l3 => intro _ _ b s; rfl
  simp only []
  rw [forIn_fields_id fs _ ?d1 ?d2 ?d3]
  case d1 => intro b s; rfl
  case d2 => intro b s; rfl
  case d3 => intro _ _ b s; rfl
  simp only []
  rw [filterMap_ktrees_nil fs _ ?a1 ?a2 ?a3]
  case a1 => rfl
  case a2 => rfl
  case a3 => intro _ _; rfl
  simp only [List.mapM_nil, pure, StateT.pure, Except.pure]
  rw [filterMap_ktrees_nil fs _ ?m1 ?m2 ?m3]
  case m1 => rfl
  case m2 => rfl
  case m3 => intro _ _; rfl
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.map]
  rfl

/-! ## Closed forms of the two loops -/

/-- The export-loop counts after `k` functions. -/
def cnt (k : Nat) : List (Target.ExternKind × Nat) := if k = 0 then [] else [(.func, k)]

theorem count_cnt (k : Nat) : Resolve.count (cnt k) .func = k := by
  unfold cnt; split <;> simp_all [Resolve.count]

theorem bump_cnt (k : Nat) : Resolve.bump (cnt k) .func = cnt (k + 1) := by
  unfold cnt Resolve.bump; split <;> simp_all [Resolve.count]

theorem foldl_expStep : ∀ (L : List (String × KFn)) (k : Nat) (E : List Target.Export),
    (L.zipIdx k).foldl (fun b x => expStep x b) (E, cnt k) =
      (E ++ (L.zipIdx k).map fun x => { name := x.1.1, kind := .func, index := x.2 },
        cnt (k + L.length))
  | [], k, E => by simp
  | p :: L, k, E => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [show expStep (p, k) (E, cnt k) = (E ++ [{ name := p.1, kind := .func, index := k }],
      cnt (k + 1)) by simp only [expStep, count_cnt, bump_cnt], foldl_expStep L (k + 1)]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem exports_kpayload (fs : List (String × KFn)) :
    (kpayload fs).exports =
      fs.zipIdx.map fun x => { name := x.1.1, kind := .func, index := x.2 } := by
  have := foldl_expStep fs 0 []
  simp only [kpayload]
  rw [show (([] : List Target.Export), ([] : List (Target.ExternKind × Nat))) = ([], cnt 0)
    from rfl,
    this]
  simp

theorem foldl_kstep {α β : Type} : ∀ (L : List ((String × KFn) × Nat)) (k : Nat)
    (b : List Target.Code × List α × List (Nat × List (Nat × String)) × List β),
    ((L.zipIdx k).foldl (fun b p => kstep p.2 p.1 b) b).1 =
      b.1 ++ L.map fun x => { locals := [], body := kbcode x.1.2.2 }
  | [], k, b => by simp
  | x :: L, k, b => by
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [foldl_kstep L (k + 1)]
    simp [kstep]

theorem code_kpayload (fs : List (String × KFn)) :
    (kpayload fs).code = fs.zipIdx.map fun x => { locals := [], body := kbcode x.1.2.2 } := by
  simp only [kpayload]
  rw [foldl_kstep]
  simp

/-! ## Bridge -/

theorem toCoreRec_types :
    Bridge.mapRes Bridge.toCoreRec ([kgroup .i32, kgroup .i64].map Target.RecType.eraseNames) =
      .ok [⟨[binSubType .i32]⟩, ⟨[binSubType .i64]⟩] := by
  with_unfolding_all rfl

theorem toCoreIdx_tyNum (t : Silmaril.Wasm.IntType) :
    Bridge.toCoreIdx (k := .type_) "type index" (tyNum t) = .ok (tyIdx t) := by
  cases t <;> rfl

theorem toCoreFuncs_ktrees {n : Nat} (hn : n ≤ 2 ^ 32) :
    ∀ L : List ((String × KFn) × Nat), (∀ x ∈ L, x.1.2.2.callsBelow n = true) →
      Bridge.toCoreFuncs (L.map fun x => tyNum x.1.2.1)
          (L.map fun x => { locals := [], body := kbcode x.1.2.2 }) =
        .ok (L.map fun x => kfnFunc x.1.2)
  | [], _ => rfl
  | ((name, ⟨t, c⟩), i) :: L, h => by
    have hc := h _ (List.mem_cons_self ..)
    have ih := toCoreFuncs_ktrees hn L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, Bridge.toCoreFuncs, toCoreIdx_tyNum, Bridge.mapRes,
      toCore_kbcode hn c hc, ih, bind, Except.bind]
    rfl

theorem toCoreExports_ktrees :
    ∀ L : List ((String × KFn) × Nat), (∀ x ∈ L, x.2 < 2 ^ 32) →
      Bridge.mapRes Bridge.toCoreExport
          (L.map fun x => { name := x.1.1, kind := .func, index := x.2 }) =
        .ok (L.map fun x => ⟨x.1.1, .func (fidx x.2)⟩)
  | [], _ => rfl
  | (p, i) :: L, h => by
    have hi := h _ (List.mem_cons_self ..)
    have ih := toCoreExports_ktrees L (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have he : Bridge.toCoreExport { name := p.1, kind := .func, index := i } =
        .ok ⟨p.1, .func (fidx i)⟩ := by
      have hx : Convert.idx i = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
      simp only [Bridge.toCoreExport, Bridge.toCoreIdx, hi, ↓reduceDIte, fidx, hx]
      rfl
    simp only [List.map_cons, Bridge.mapRes, he, ih, bind, Except.bind]

/-- **Bridge** maps the payload to the original Wasm module. -/
theorem bridge_ktrees (fs : List (String × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    ∃ l, Bridge.toCoreModule (kpayload fs) = .ok (ktreesMod fs, l) := by
  have hf := toCoreFuncs_ktrees (n := fs.length) (by omega) fs.zipIdx (fun x hx => by
    obtain ⟨h1, h2⟩ := List.mem_zipIdx' hx
    exact hc _ (h2 ▸ List.getElem_mem h1))
  have he := toCoreExports_ktrees fs.zipIdx (fun x hx => by
    have := (List.mem_zipIdx' hx).1; omega)
  have hfun : (kpayload fs).functions = fs.zipIdx.map fun x => tyNum x.1.2.1 := rfl
  have hty : (kpayload fs).types = [kgroup .i32, kgroup .i64].map Target.RecType.eraseNames := rfl
  refine ⟨{ tableInit := [] }, ?_⟩
  unfold Bridge.toCoreModule
  have h1 : (fs.zipIdx.map fun x => kfnFunc x.1.2) = fs.map fun p => kfnFunc p.2 := by
    rw [show (fun x : (String × KFn) × Nat => kfnFunc x.1.2) = (fun p => kfnFunc p.2) ∘ (·.1)
      from rfl, ← List.map_map, List.zipIdx_map_fst]
  rw [hfun, code_kpayload, hf, exports_kpayload, he, hty, toCoreRec_types, h1]
  rfl

/-! ## The module equation -/

/-- **Resolve, then Bridge**: production `resolveToCore` of `ktreesLowered fs` is `ktreesMod fs`. -/
theorem resolveToCore_ktrees (fs : List (String × KFn)) (hlen : fs.length ≤ 2 ^ 32)
    (hc : ∀ p ∈ fs, p.2.2.callsBelow fs.length = true) :
    resolveToCore (ktreesLowered fs) = .ok (ktreesMod fs) := by
  have hm := module_ktrees fs hc
  obtain ⟨l, hb⟩ := bridge_ktrees fs hlen hc
  unfold resolveToCore
  cases h : Resolve.module_ {} (ktreesLowered fs) with
  | error err => rw [h] at hm; cases hm
  | ok o =>
    rw [h] at hm
    have hp : o.payload = kpayload fs := by simpa [Except.map] using hm
    simp only [bind, Except.bind, hp, hb]
    rfl

/-! ## The pipeline -/

/-- The source prefix of `ktreesMod fs`: decompile, render, then parse. -/
theorem roundTrip_sourcePrefix_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    ∃ p, RoundTrip.sourcePrefix (ktreesMod fs) = .ok p ∧ SameUpToLoc p (ktreesAst fs) := by
  obtain ⟨p, hp, hsame⟩ := parseString_ktreesText fs
  refine ⟨p, ?_, hsame⟩
  simp only [RoundTrip.sourcePrefix, decompile_ktreesMod fs hlen hnd hcalls, render_ktreesAst fs,
    hp, Except.mapError, bind, Except.bind]

theorem callsBelow_of_callsOk_fs (fs : List (String × KFn)) (h : callsOk fs = true) :
    ∀ p ∈ fs, p.2.2.callsBelow fs.length = true := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simpa using callsBelow_of_callsOk p.2.2 this

/-- **The pipeline**, given the lowering obligation. -/
theorem pipeline_ktrees_of (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) (hL : Task.lowerKTrees fs) :
    RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs) := by
  obtain ⟨p, hp, hsame⟩ := roundTrip_sourcePrefix_ktrees fs hlen hnd hcalls
  unfold RoundTrip.pipeline
  rw [hp]
  show RoundTrip.compileCore p = _
  rw [compileCore_eq, hL p hsame]
  exact resolveToCore_ktrees fs hlen.le (callsBelow_of_callsOk_fs fs hcalls)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesModule
