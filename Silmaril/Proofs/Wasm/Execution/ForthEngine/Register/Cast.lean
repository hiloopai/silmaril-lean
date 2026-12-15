module

public import Silmaril.Wasm.Execution.ForthEngine.Register.Prepare.Thms
import Silmaril.Wasm.Execution.Core.Soundness.InstantiationAlloc
import Silmaril.Wasm.Execution.Core.Soundness.StateFacts
import Silmaril.Wasm.Binaryen.Pass.DirectizeCast

/-! # The cast at an imported function's declared type -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs

open Core Validation

variable {H : Type} {P : Numerics.Profile} {host : HostSemantics H}

private theorem linked {s : Store H} {C : Context} {ds : List Import}
    {xts : List CExternType} {as : List ExternAddr}
    (imports : List.Forall₂ (ImportOk C) ds xts)
    (actual : List.Forall₂ (ExternAddrOk s) as xts)
    (funcs : ∀ im ∈ ds, ∃ ty, im.type = .func ty) :
    as = (ExternAddr.funcs as).map ExternAddr.func ∧
      List.Forall₂ (fun im a => ∃ d, ImportOk C im (.func d) ∧ ExternAddrOk s (.func a) (.func d))
        ds (ExternAddr.funcs as) := by
  induction imports generalizing as with
  | nil => cases actual; exact ⟨rfl, .nil⟩
  | @cons im xt ds xts ok _ ih =>
    obtain ⟨ty, typ⟩ := funcs im (by simp)
    have hx := ok.1
    rw [typ, Context.closeExtern?] at hx
    obtain ⟨dt, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    cases actual with
    | @cons a _ as _ addr more =>
      obtain ⟨inv, tail⟩ := ih more fun im hin => funcs im (by simp [hin])
      have kind := addr.kind_eq
      cases a <;> simp [ExternAddr.kind, CExternType.kind] at kind
      exact ⟨congrArg _ inv, .cons ⟨dt, ok, addr⟩ tail⟩

private theorem func_kept {s : Store H} {a : Nat} {rt : CRefType}
    (ok : RefOk s (.func a) rt) :
    ∃ fi, s.funcs[a]? = some fi ∧
      ∀ (t : Store H), t.funcs[a]? = some fi → RefOk t (.func a) rt := by
  obtain ⟨_, hit, sub, _⟩ := ok.principal
  obtain ⟨fi, old, rfl⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨fi, old, fun t new => ?_⟩
  rcases sub with rfl | ⟨valid, compat⟩
  · exact .func new
  · exact .sub (.func new) valid compat

variable {input : Entry.ModuleInput H} {ready : Entry.Ready H} {n i : Nat} {im : Import} {ty : TypeIdx}

theorem readyAfter_cast (shape : Shape input.module_ n) (h : Entry.ReadyAfter P host input ready)
    (imported : input.module_.imports[i]? = some im) (expected : im.type = .func ty) :
    ∃ a fi, input.imports[i]? = some (.func a) ∧ ready.instance_.funcs[i]? = some a ∧
      input.store.funcs[a]? = some fi ∧ ready.store.funcs[a]? = some fi ∧
      ∀ (t : Store H), t.funcs[a]? = some fi →
        RefOk t (.func a) (ready.instance_.instRef ⟨true, .typeIdx ty⟩) := by
  obtain ⟨⟨_, _, valid, actual⟩, _, _, alloc, endStore⟩ := (Register.readyAfter_iff shape).mp h
  cases valid with
  | mk types imports _ _ _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨order, slots⟩ := linked imports actual shape.providers
    obtain ⟨hi, him⟩ := List.getElem?_eq_some_iff.mp imported
    have ha : i < (ExternAddr.funcs input.imports).length := slots.length_eq ▸ hi
    let a := (ExternAddr.funcs input.imports)[i]
    obtain ⟨d, imok, addr⟩ := slots.get hi ha
    have lookup := imok.1
    simp only [List.get_eq_getElem, him, expected, Context.closeExtern?, Option.map_eq_some_iff,
      CExternType.func.injEq, exists_eq_right] at lookup
    have typeOk := TypesOk.tyOk_empty types d (List.mem_of_getElem? lookup)
    obtain ⟨_, _, _, _, _, _, inst, stores⟩ := allocModule?_inv alloc
    have hit : ready.instance_.types[ty.toNat]? = some d := by
      rw [inst, allocTypes_eq types]
      exact lookup
    have cast : RefOk input.store (.func a) (ready.instance_.instRef ⟨true, .typeIdx ty⟩) := by
      rw [Binaryen.DirectizeCast.instRef_typeIdx hit]
      exact .sub (addr.func_ref a d rfl rfl) (.ref (.use (.dt typeOk))) (.refNull .heapRefl)
    obtain ⟨fi, old, keep⟩ := func_kept cast
    refine ⟨a, fi, ?_, ?_, old, ?_, keep⟩
    · rw [order]
      simp [ha, a]
    · rw [inst]
      simp [List.getElem?_append_left ha, a, ha]
    · rw [endStore, stores]
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1).trans old

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
