module

public import Silmaril.Wasm.Execution.ForthEngine.Words.Link

/-! Sound and complete export resolution and persistence in a shared store. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Words.Proofs

open Core

variable {H : Type} {s t : Store H} {a : Nat} {sig : Signature} {d : Descriptor}
  {ws : Table} {dict : Dictionary} {as : List Nat} {vm : ModuleInst}

theorem resolve?_iff : resolve? s dict d = some a ↔ Resolves s dict d a := by
  unfold resolve? Resolves Bound
  simp only [Option.bind_eq_bind]
  cases dict d.moduleName with
  | none => simp
  | some mi =>
    simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
    cases Game.Accept.exportFunc? mi d.exportName with
    | none => simp
    | some b =>
      simp only [Option.bind_some, Option.some.injEq]
      cases h : s.funcs[b]? with
      | none => by_cases hb : b = a <;> simp_all
      | some fi =>
        rcases fi with ⟨ty, owner, code⟩
        cases code <;> by_cases hb : b = a <;> simp_all

theorem resolveAll?_iff : resolveAll? s dict ws = some as ↔ List.Forall₂ (Resolves s dict) ws as := by
  unfold resolveAll?
  induction ws generalizing as with
  | nil => cases as <;> simp
  | cons d ws ih =>
    rw [List.mapM_cons]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, resolve?_iff, ih]
    cases as <;> simp

theorem bound_prefix (h : Bound s a sig) (he : s.funcs <+: t.funcs) : Bound t a sig := by
  obtain ⟨mi, fn, hf⟩ := h
  obtain ⟨_, eq⟩ := he
  refine ⟨mi, fn, ?_⟩
  rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1, hf]

theorem installed_prefix (h : Installed s vm ws) (he : s.funcs <+: t.funcs) : Installed t vm ws := by
  intro i d hd
  obtain ⟨a, ha, hb⟩ := h i d hd
  exact ⟨a, ha, bound_prefix hb he⟩

theorem installed (hr : resolveAll? s dict ws = some as) (prefix_ : as <+: vm.funcs)
    (he : s.funcs <+: t.funcs) : Installed t vm ws := by
  have hr' := resolveAll?_iff.mp hr
  intro i d hd
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  have hj : i < as.length := hr'.length_eq ▸ hi
  obtain ⟨_, _, _, hb⟩ := hr'.get hi hj
  obtain ⟨_, eq⟩ := prefix_
  exact ⟨as[i], by rw [← eq, List.getElem?_append_left hj, List.getElem?_eq_getElem hj],
    bound_prefix hb he⟩

theorem imports_ok (hr : resolveAll? s dict ws = some as) :
    List.Forall₂ (ExternAddrOk s) (as.map ExternAddr.func) (ws.map fun d => .func d.sig.defined) := by
  have hr' := resolveAll?_iff.mp hr
  clear hr
  induction hr' with
  | nil => exact .nil
  | cons h _ ih =>
    obtain ⟨_, _, _, mi, fn, hf⟩ := h
    exact .cons (.func hf) ih

end Silmaril.Wasm.Execution.ForthEngine.Words.Proofs
