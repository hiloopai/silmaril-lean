module

public import Silmaril.Wasm.Component.ForthEngine.Session.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Module.Thms

/-! # Deriving the Component interface from installed Core functions -/

public section
namespace Silmaril.Wasm.ForthEngineComponent.Proofs
open Component Component.Reference Component.Reference.DirectLift Component.Runtime
open Execution.Core Execution.ForthEngine
open Silmaril.Proofs.Wasm.Component.Reference (Store.mapH)

private theorem methodType (e : Module.Export) :
    Wasm.Validation.Expand e.defined (fnOf (Method.call e).export_.ty.flat).toComp := by
  have h := e.expand
  cases e <;> exact h

private theorem mapped {s : Store (CanonHost Root.engine)} {mi : ModuleInst}
    {i : Nat} {f : Func} {ty : Wasm.Validation.DefType}
    (h : s.funcs[i]? = some ⟨ty, mi, .wasm f⟩) :
    (Store.mapH (fun _ => (0 : Nat)) s).funcs[i]? = some ⟨ty, mi, .wasm f⟩ := by
  simp only [Store.mapH, List.getElem?_map, h, Option.map_some]
  rfl

theorem methods {registered : Bool} {shared : Store (CanonHost Root.engine)}
    {mi : ModuleInst} {n base : Nat} {b : Module.Bodies}
    (h : Module.Installed shared mi n base b)
    (init : registered = true → Game.Accept.exportFunc? mi "initialize" = some (base + 10) ∧
      ∃ f, shared.funcs[base + 10]? = some ⟨Module.Export.reset.defined, mi, .wasm f⟩)
    (e : Method) (he : e ∈ Method.all registered) :
    Game.Accept.exportFunc? mi e.name = some (base + e.ordinal) ∧
      ∃ fi, (Store.mapH (fun _ => (0 : Nat)) shared).funcs[base + e.ordinal]? = some fi ∧
        Wasm.Validation.Expand fi.type (fnOf e.export_.ty.flat).toComp := by
  cases e with
  | call e => exact ⟨h.lookup e, _, mapped (h.atFunc e), methodType e⟩
  | «initialize» =>
    have enabled : registered = true := by
      cases registered
      · contradiction
      · rfl
    obtain ⟨lookup, _, code⟩ := init enabled
    exact ⟨lookup, _, mapped code, methodType .reset⟩

variable {ws : Words.Table} {b : Module.Bodies} {x : Module.Extra}
  {H : Type} {s t : Store H} {mi : ModuleInst} {imports : List ExternAddr}

private theorem funcs_of_imports
    (h : List.Forall₂ (ExternAddrOk s) imports (ws.map fun d => .func d.sig.defined)) :
    ∃ as : List Nat, imports = as.map .func ∧ as.length = ws.length := by
  induction ws generalizing imports with
  | nil => cases h; exact ⟨[], rfl, rfl⟩
  | cons d ds ih =>
    cases h with
    | cons head tail =>
      obtain ⟨as, rfl, length⟩ := ih tail
      have kind := head.kind_eq
      rename_i a
      cases a <;> cases kind
      exact ⟨_ :: as, rfl, congrArg Nat.succ length⟩

private abbrev profile := SingleThreaded.profile SingleThreaded.neverFail

private theorem exprsFuncs {f g : Execution.Core.Frame} {es : List Expr} {rs : List Ref}
    (h : EvalExprs profile SingleThreaded.Det.noHost s f es t g rs) : t.funcs = s.funcs := by
  induction h with
  | nil => rfl
  | cons he _ ih => exact ih.trans (Engine.Core3.Typed.Steps.funcs_eq he)

private theorem exprssFuncs {f g : Execution.Core.Frame} {es : List (List Expr)} {rs : List (List Ref)}
    (h : EvalExprss profile SingleThreaded.Det.noHost s f es t g rs) : t.funcs = s.funcs := by
  induction h with
  | nil => rfl
  | cons he _ ih => exact ih.trans (exprsFuncs he)

/-- Initializer evaluation and segment application preserve the function
arena. Only allocation grows it, starting at the same fresh address. -/
private theorem allocation (hn : ws.length + 10 ≤ 2 ^ 32)
    (prep : Engine.Core3.prepareE? s (Module.assemble ws b x) imports = some (t, mi, none)) :
    ∃ (u v : Store H) (as : List Nat), as.length = ws.length ∧ u.funcs = s.funcs ∧
      v.funcs = t.funcs ∧ Module.Allocated u v mi as ws b x := by
  obtain ⟨_, _, _, hm, hi, run, rfl, _⟩ := Engine.Core3.Typed.prepareE?_inv prep
  rw [Module.imports_eq hn (Wasm.Validation.validate?_sound hm)] at hi
  obtain ⟨as, rfl, len⟩ := funcs_of_imports (externAddrsOk?_sound hi)
  rw [instantiateOnce?_of_nil rfl] at run
  obtain ⟨_, hp, rfl⟩ := prepareDirect?_frame run
  obtain ⟨_, hp', steps⟩ := prepareDirect?_steps (P := profile) (host := SingleThreaded.Det.noHost)
    evalConst?_evalSound run
  rw [hp] at hp'
  cases hp'
  have finish := Engine.Core3.Typed.Steps.funcs_eq steps
  unfold prepare? at hp
  split at hp
  next =>
    simp only [show (Module.assemble ws b x).globals = [] from rfl, List.map_nil, evalGlobals?] at hp
    split at hp
    · cases hp
    · rename_i hT
      split at hp
      · cases hp
      · rename_i hE
        split at hp
        · cases hp
        · rename_i alloc
          cases hp
          have pre := (exprssFuncs (evalExprss?_sound evalConst?_evalSound hE)).trans
            (exprsFuncs (evalExprs?_sound evalConst?_evalSound hT))
          exact ⟨_, _, as, len, pre, finish.symm, Module.allocated hn len alloc⟩
  next => cases hp

private theorem initAt {as : List Nat} (al : Module.Allocated s t mi as ws b x)
    (len : as.length = ws.length) (bound : ws.length + 10 < 2 ^ 32) {f : Func}
    (hf : x.funcs[0]? = some f) (ht : f.type = Module.Export.reset.typeIdx ws.length)
    (he : x.exports[0]? = some ⟨"initialize", .func (Words.idx (ws.length + 10))⟩) :
    Game.Accept.exportFunc? mi "initialize" = some (s.funcs.length + 10) ∧
      t.funcs[s.funcs.length + 10]? = some ⟨Module.Export.reset.defined, mi, .wasm f⟩ := by
  refine ⟨?_, al.localAt (i := 10) hf (ht ▸ al.installed.typeAt .reset)⟩
  have inRange : 10 < 10 + x.funcs.length := by
    obtain ⟨_, _⟩ := List.getElem?_eq_some_iff.mp hf
    omega
  have slot : mi.funcs[(Words.idx (ws.length + 10)).toNat]? = some (s.funcs.length + 10) := by
    rw [show (Words.idx (ws.length + 10)).toNat = ws.length + 10 from Nat.mod_eq_of_lt bound,
      al.functions, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left,
      List.getElem?_map, List.getElem?_range inRange]
    rfl
  have exps := al.exports
  cases hx : x.exports with
  | nil => simp [hx] at he
  | cons x0 rest =>
    simp only [hx, List.getElem?_cons_zero, Option.some.injEq] at he
    simp only [Module.assemble, hx, he, List.mapM_append, Module.Export.all, List.map_cons,
      List.map_nil, List.mapM_cons, List.mapM_nil, Module.Export.decl, allocExport?, slot,
      al.installed.index, Option.map_some, Option.bind_eq_bind, Option.bind_some] at exps
    cases hr : rest.mapM (allocExport? mi) with
    | none => simp [hr] at exps
    | some more =>
      simp [hr] at exps
      unfold Game.Accept.exportFunc?
      rw [← exps]
      rfl

theorem prepare_entries {registered : Bool} (bound : ws.length + (Method.all registered).length ≤ 2 ^ 32)
    (init : registered = true →
      x.exports[0]? = some ⟨"initialize", .func (Words.idx (ws.length + 10))⟩ ∧
      ∃ f, x.funcs[0]? = some f ∧ f.type = Module.Export.reset.typeIdx ws.length)
    (prep : Engine.Core3.prepareE? s (Module.assemble ws b x) imports = some (t, mi, none)) :
    Module.Installed t mi ws.length s.funcs.length b ∧
      (registered = true → Game.Accept.exportFunc? mi "initialize" = some (s.funcs.length + 10) ∧
        ∃ f, x.funcs[0]? = some f ∧
          t.funcs[s.funcs.length + 10]? = some ⟨Module.Export.reset.defined, mi, .wasm f⟩) := by
  have size : 10 ≤ (Method.all registered).length := by cases registered <;> decide
  obtain ⟨u, v, _, len, before, after, al⟩ := allocation (by omega) prep
  have keep : v.funcs <+: t.funcs := by rw [after]
  refine ⟨before ▸ al.installed.of_prefix keep, fun enabled => ?_⟩
  obtain ⟨exported, f, fn, ty⟩ := init enabled
  rw [enabled] at bound
  have bound' : ws.length + 10 < 2 ^ 32 := bound
  obtain ⟨lookup, code⟩ := initAt al len bound' fn ty exported
  exact ⟨before ▸ lookup, f, fn, after ▸ before ▸ code⟩

end Silmaril.Wasm.ForthEngineComponent.Proofs
