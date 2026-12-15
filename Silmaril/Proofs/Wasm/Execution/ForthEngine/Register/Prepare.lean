module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Prepare.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Thms
public import Silmaril.Wasm.Execution.Core.Entry.Defs
import Silmaril.Wasm.Execution.Core.Soundness.InstantiationAlloc
import Silmaril.Wasm.Execution.Core.Properties
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Allocate
import Silmaril.Wasm.Execution.ForthEngine.Register.Forced.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Register.Table

/-! # Actual Core preparation of the private table -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs

open Core Validation

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}
  {s t : Store H} {m : Wasm.Module} {mi : ModuleInst}
  {imps : List ExternAddr} {n : Nat}

private theorem kinds {C : Context} {ds : List Import} {xts : List CExternType}
    (imports : List.Forall₂ (ImportOk C) ds xts)
    (functions : ∀ im ∈ ds, ∃ ty, im.type = .func ty) :
    (CExternType.funcs xts).length = ds.length ∧ CExternType.tables xts = [] := by
  induction imports with
  | nil => exact ⟨rfl, rfl⟩
  | @cons d xt ds xts valid _ ih =>
    obtain ⟨ty, tyEq⟩ := functions d (by simp)
    obtain ⟨cnt, none⟩ := ih fun im hin => functions im (by simp [hin])
    have hx := valid.1
    rw [tyEq, Context.closeExtern?] at hx
    obtain ⟨dt, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp [CExternType.funcs, CExternType.tables, cnt, none]

private theorem addresses (shape : Shape m n)
    (ok : ∃ xtE xtI, ModuleOk m ⟨xtI, xtE⟩ ∧ List.Forall₂ (ExternAddrOk s) imps xtI) :
    (ExternAddr.funcs imps).length = n ∧ ExternAddr.tables imps = [] := by
  obtain ⟨_, _, valid, actual⟩ := ok
  cases valid with
  | mk _ imports _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨cnt, none⟩ := kinds imports shape.providers
    refine ⟨(ExternAddrOk.forall₂_funcs actual).length_eq.trans (cnt.trans shape.count), ?_⟩
    exact List.eq_nil_of_length_eq_zero (by rw [(ExternAddrOk.forall₂_tables actual).length_eq, none]; rfl)

private theorem forced_values {c : Config H} {f g : Frame} {vs us : List Val}
    (run : Forced P host c ⟨s, f, vals vs⟩)
    (other : Steps P host c ⟨t, g, vals us⟩) :
    (⟨t, g, vals us⟩ : Config H) = ⟨s, f, vals vs⟩ := by
  exact (run.ends (fun _ => Step.not_vals) (fun _ => Step.not_vals)).mp other

private theorem forced_refs {f g : Frame} {es : List Expr} {refs got : List Ref}
    (evals : List.Forall₂
      (fun e r => Forced P host ⟨s, f, expression e⟩ ⟨s, f, vals [.ref r]⟩) es refs) :
    EvalExprs P host s f es t g got ↔ t = s ∧ g = f ∧ got = refs := by
  induction evals generalizing t g got with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact .nil
  | cons run _ ih =>
    constructor
    · intro h
      cases h with
      | cons he hs =>
        have eq := forced_values run he
        simp only [Config.mk.injEq, vals, List.map_cons, List.map_nil, Val.toAdmin, List.cons.injEq,
          Admin.ref.injEq, and_true] at eq
        obtain ⟨rfl, rfl, rfl⟩ := eq
        obtain ⟨rfl, rfl, rfl⟩ := ih.mp hs
        exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact .cons run.steps (ih.mpr ⟨rfl, rfl, rfl⟩)

private theorem null_init {f g : Frame} {got : List Ref} :
    EvalExprs P host s f [(table n).init] t g got ↔ t = s ∧ g = f ∧ got = [.null] := by
  apply forced_refs
  refine .cons ?_ .nil
  exact Forced.head (host := host) (vs := []) (args := []) (rest := [])
    (i := .refNull (.abstract .func)) (by decide) trivial (.reference (.refNull _))

private theorem provider_init {f g : Frame} {got : List Ref} {as : List Nat}
    (fits : n < 2 ^ 32) (cnt : as.length = n) (fs : f.module.funcs.take n = as) :
    EvalExprs P host s f (declarations n).init t g got ↔ t = s ∧ g = f ∧ got = as.map Ref.func := by
  apply forced_refs
  apply List.forall₂_of_length_eq_of_get
  · simp [declarations, cnt]
  · intro i hi hj
    have h : i < n := by simpa [declarations] using hi
    have hit : f.module.funcs[(provider i).toNat]? = some (as[i]'(by omega)) := by
      have e := congrArg (·[i]?) fs
      simpa [provider_idx (h.trans fits), h, cnt] using e
    have run := Forced.head (P := P) (host := host) (vs := []) (args := []) (rest := [])
      (i := .refFunc (provider i)) (by simp [SingleThreaded.Det.famOf]) trivial
      (.reference (.refFunc (s := s) hit))
    simpa [declarations, expression, vals, Val.toAdmin] using run

private theorem initial_take (cnt : (ExternAddr.funcs imps).length = n) :
    (ModuleInst.initial s m imps).funcs.take n = ExternAddr.funcs imps := by
  simp [ModuleInst.initial, ← cnt]

private theorem drop_segment {refs : List Ref} (shape : Shape m n)
    (alloc : allocModule? s m imps [] [.null] [refs] = some (t, mi)) :
    Forced P host ⟨t, { module := mi }, [.plain (.elemDrop ⟨0⟩)]⟩
      ⟨t.setElem s.elems.length [], { module := mi }, []⟩ := by
  obtain ⟨_, _, _, _, _, _, inst, stores⟩ := allocModule?_inv alloc
  have addr : mi.elems = [s.elems.length] := by rw [inst]; simp [shape.elems]
  have es : t.elems = s.elems ++ [⟨.ref true (.abs .func), refs⟩] := by
    rw [stores, shape.elems]
    rfl
  have hit : t.elem? { module := mi } ⟨0⟩ =
      some (s.elems.length, ⟨.ref true (.abs .func), refs⟩) := by
    simp [Store.elem?, show (⟨0⟩ : ElemIdx).toNat = 0 from rfl, addr, es]
  exact Forced.head (host := host) (vs := []) (args := []) (rest := [])
    (i := .elemDrop ⟨0⟩) (by decide) trivial (.table (.elemDrop hit))

private theorem instantiate_iff {c : Config H} (shape : Shape m n) :
    Instantiate P host s m imps c ↔
      (∃ xtE xtI, ModuleOk m ⟨xtI, xtE⟩ ∧ List.Forall₂ (ExternAddrOk s) imps xtI) ∧
      n < 2 ^ 32 ∧ ∃ t mi,
        allocModule? s m imps [] [.null] [(ExternAddr.funcs imps).map Ref.func] = some (t, mi) ∧
        c = ⟨t, { module := mi }, [.plain (.elemDrop ⟨0⟩)]⟩ := by
  constructor
  · rintro ⟨valid, bounded, s₁, s₂, s₃, s₄, f₁, f₂, f₃, gs, ts, es, mi, globals, tabs, elems, alloc, code⟩
    have cnt := (addresses shape valid).1
    have fits := bounded.2.2.2 (declarations n) (by simp [shape.elems])
    simp only [declarations, List.length_map, List.length_range] at fits
    simp only [shape.globals, List.map_nil] at globals
    cases globals
    simp only [shape.tables, List.map_cons, List.map_nil] at tabs
    obtain ⟨rfl, rfl, rfl⟩ := null_init.mp tabs
    simp only [shape.elems, List.map_cons, List.map_nil] at elems
    cases elems with
    | cons init tail =>
      cases tail
      obtain ⟨rfl, rfl, rfl⟩ := (provider_init fits cnt (initial_take cnt)).mp init
      rw [shape.elems, shape.data, shape.start] at code
      exact ⟨valid, fits, _, _, alloc, code⟩
  · rintro ⟨valid, fits, t, mi, alloc, rfl⟩
    let f : Frame := ⟨[], ModuleInst.initial s m imps⟩
    have cnt := (addresses shape valid).1
    refine ⟨valid, ?_, s, s, s, t, f, f, f, [], [.null], _, mi, ?_, ?_, ?_, alloc, ?_⟩
    · simpa [shape.data, shape.elems, declarations] using fits
    · rw [shape.globals]
      exact .nil
    · rw [shape.tables]
      exact null_init.mpr ⟨rfl, rfl, rfl⟩
    · rw [shape.elems]
      exact .cons ((provider_init fits cnt (initial_take cnt)).mpr ⟨rfl, rfl, rfl⟩) .nil
    · rw [shape.elems, shape.data, shape.start]
      rfl

variable {input : Entry.ModuleInput H} {ready : Entry.Ready H}

theorem readyAfter_iff (shape : Shape input.module_ n) :
    Entry.ReadyAfter P host input ready ↔
      (∃ xtE xtI, ModuleOk input.module_ ⟨xtI, xtE⟩ ∧
        List.Forall₂ (ExternAddrOk input.store) input.imports xtI) ∧
      n < 2 ^ 32 ∧ ∃ t,
        allocModule? input.store input.module_ input.imports [] [.null]
          [(ExternAddr.funcs input.imports).map Ref.func] = some (t, ready.instance_) ∧
        ready.store = t.setElem input.store.elems.length [] := by
  constructor
  · rintro ⟨source, ⟨s', f', xs⟩, init, ⟨hs, ret⟩, rfl⟩
    obtain ⟨ok, fits, t, mi, alloc, rfl⟩ := (instantiate_iff shape).mp init
    change xs = vals [] at ret
    subst xs
    have run := drop_segment (P := P) (host := host) shape alloc
    have eq := forced_values (vs := []) run hs
    exact ⟨ok, fits, t, alloc, congrArg Config.store eq⟩
  · rintro ⟨ok, fits, t, alloc, endStore⟩
    have run := drop_segment (P := P) (host := host) shape alloc
    refine ⟨_, _, (instantiate_iff shape).mpr ⟨ok, fits, t, ready.instance_, alloc, rfl⟩, ⟨run.steps, rfl⟩, ?_⟩
    exact congrArg (fun s' => Entry.Ready.mk s' ready.instance_) endStore

theorem readyAfter (shape : Shape input.module_ n) (h : Entry.ReadyAfter P host input ready) :
    Rep ready.store ready.instance_ n false ∧ address ready.instance_ = input.store.tables.length ∧
      ready.instance_.funcs.take n = ExternAddr.funcs input.imports := by
  obtain ⟨valid, fits, _, alloc, endStore⟩ := (readyAfter_iff shape).mp h
  obtain ⟨cnt, none⟩ := addresses shape valid
  obtain ⟨rep, addr, funcs⟩ := allocated fits cnt none shape.tables alloc
  exact ⟨rep.preserve (by rw [endStore]; rfl), addr, funcs⟩

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
