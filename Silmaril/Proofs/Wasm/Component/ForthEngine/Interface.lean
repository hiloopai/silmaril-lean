module

public import Silmaril.Wasm.Component.ForthEngine.Interface.Scalar
import Silmaril.Wasm.Component.ForthEngine.Surface.Thms

/-! # Binding scalar Forth calls to the initialized Component functions -/

public section
namespace Silmaril.Wasm.ForthEngineComponent.Proofs
open Component Component.Reference Component.Reference.DirectLift Execution.Core Game SingleThreaded

variable {P : Numerics.Profile} {registered : Bool} {addr : Method → Nat} {s : Store Nat}

private theorem validIndex (j : Fin (scalar registered addr s).exports.length) :
    j.val < (Method.all registered).length := by
  simpa [scalar] using j.isLt

private theorem entry (j : Fin (scalar registered addr s).exports.length) :
    let e := (Method.all registered)[j.val]'(validIndex j)
    (scalar registered addr s).addr j = addr e ∧
      (scalar registered addr s).exports.get j = fnOf e.export_.ty.flat := by
  rw [List.get_eq_getElem]
  simp [ScalarInstance.addr, scalar, List.getD, List.getElem?_eq_getElem (validIndex j)]

theorem scalar_ok (ok : StoreOk s)
    (noHost : ∀ fi ∈ s.funcs, ∀ h, fi.code ≠ .host h)
    (typed : ∀ e ∈ Method.all registered, ∃ fi, s.funcs[addr e]? = some fi ∧
      Validation.Expand fi.type (fnOf e.export_.ty.flat).toComp) :
    (scalar registered addr s).WellFormed s := by
  refine ⟨ok, by simp [scalar], ?_, ?_⟩
  · intro j
    obtain ⟨atAddr, sig⟩ := entry j
    rw [atAddr, sig]
    exact typed _ (List.getElem_mem (validIndex j))
  · intro _ fi h he host
    exact (noHost fi (List.mem_of_getElem? he) h host).elim

private theorem arguments (xs : List (BitVec 32)) :
    let ts := List.replicate xs.length ValTy.u32
    List.Forall₂ ScalarType.HasVal ((ValTy.flatList ts).map .num) (xs.map Execution.Core.Val.i32) ∧
      (lowerArgs ts (xs.map Component.Val.u32)).map ofFlat = xs.map Execution.Core.Val.i32 ∧
      ValTy.checkList ts (xs.map Component.Val.u32) = true := by
  induction xs with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons, List.replicate_succ, List.map_cons]
    exact ⟨.cons ⟨x, rfl⟩ ih.1, congrArg (List.cons (Execution.Core.Val.i32 x)) ih.2.1, ih.2.2⟩

private theorem direct (m : Method) :
    floatFreeList m.export_.ty.params = true ∧ floatFreeList m.export_.ty.results = true ∧
    (ValTy.flatList m.export_.ty.params).length ≤ 16 ∧ m.export_.ty.results.length ≤ 1 ∧
    (ValTy.flatList m.export_.ty.results).length ≤ 1 := by
  cases m with
  | call e => cases e <;> decide
  | «initialize» => decide

theorem query_exists (i : Input registered) :
    ∃ q : Session.Query (scalar registered addr s),
      Session.Bound (P := P) (methodFuncs registered addr) (methodExports registered) q ∧
      q.export_ = i.method.export_ ∧ q.named = i.named ∧
      (scalar registered addr s).addr q.question.1 = addr i.method ∧
      q.question.2.val = i.request.args := by
  obtain ⟨n, lt, he⟩ := List.getElem_of_mem i.enabled
  let j : Fin (scalar registered addr s).exports.length := ⟨n, by simpa [scalar] using lt⟩
  have index := entry j
  dsimp only at index
  rw [show (Method.all registered)[j.val]'(validIndex j) = i.method from he] at index
  obtain ⟨atAddr, sig⟩ := index
  have args := arguments i.args
  rw [i.count] at args
  let question : (scalar registered addr s).F.Op :=
    ⟨j, i.request.args, by rw [sig]; exact args.1⟩
  let q : Session.Query (scalar registered addr s) :=
    ⟨i.method.export_, i.args.map Component.Val.u32, question, i.method.ordinal⟩
  refine ⟨q, ⟨methodExports_lookup i.enabled, ?_, ?_⟩, rfl, rfl, atAddr, rfl⟩
  · change (methodFuncs registered addr)[i.method.ordinal]? = some
      (.lifted ((scalar registered addr s).addr j) _ {} ⟨0⟩)
    rw [atAddr]
    exact methodFuncs_get i.enabled
  · intro _ wf
    obtain ⟨ap, ar, np, nr, flat⟩ := direct i.method
    exact ⟨wf, rfl, sig, args.2.1.symm, args.2.2, ap, ar, np, nr, flat⟩

end Silmaril.Wasm.ForthEngineComponent.Proofs
