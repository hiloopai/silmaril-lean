module
public import Silmaril.Wasm.V1.SOS.Success.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Success.Proofs
open Silmaril.Wasm.Execution.Core
open Silmaril.Wasm.SingleThreaded.Det

 theorem allocation (H : Type) (n : Nat) : allocModule? ({} : Store H) (source n) [] [] [] [] =
    some ((entry H n).store, (entry H n).frame.module) := rfl

 theorem instantiate_inv {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) : c = entry H n := by
  obtain ⟨s₁, s₂, s₃, s₄, f₁, f₂, f₃, valsG, refsT, refsE, mi, hg, ht, he, ha, hc⟩ := h.run
  change EvalGlobals _ _ _ _ [] [] _ _ _ at hg
  cases hg
  change EvalExprs _ _ _ _ [] _ _ _ at ht
  cases ht
  change EvalExprss _ _ _ _ [] _ _ _ at he
  cases he
  rw [allocation H n] at ha
  cases ha
  exact hc

 theorem exists_entry (H : Type) (n : Nat) :
    Instantiate .spec Reflection.targetHost {} (source n) [] (entry H n) := by
  have hi := (NopFamily.instantiated Silmaril.Wasm.Execution.Runtime.noHostCalls
    ({} : V1.Execution.Store H) n).toLime Transport.nohost_lime
  have bounds : Silmaril.Wasm.Lime1.Execution.InstantiationBounds
      ({} : Silmaril.Wasm.Lime1.Execution.Store H) (NopFamily.sourceModule n).toLime := by
    constructor <;> simp [Silmaril.Wasm.Lime1.Execution.StoreWF, NopFamily.sourceModule, Module.toLime]
  obtain ⟨c, d, hi, _⟩ := hi.toCore (Transport.nohost_core Reflection.targetHost) bounds
  exact instantiate_inv hi ▸ hi

 theorem start_step (H : Type) (n : Nat) :
    Step .spec Reflection.targetHost (entry H n) (mapped H n) :=
  .call (a := 0) (fi := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (NopFamily.instanceFor ({} : V1.Execution.Store H)) (NopFamily.function n).toLime)) rfl rfl

 theorem start_successor {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (entry H n) d) : d = mapped H n := by
  obtain ⟨a, fi, hx, hf, hd⟩ := h.call_vals_inv (us := [])
  have ha : a = 0 := Option.some.inj hx.symm
  subst a
  have hfi : fi = Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (NopFamily.instanceFor ({} : V1.Execution.Store H)) (NopFamily.function n).toLime) :=
    Option.some.inj (hf.symm.trans (by rfl))
  subst fi
  exact hd

 theorem invoke_successor {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (mapped H n) d) : d = config H n (.body n) := by
  let fi : FuncInst H := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (NopFamily.instanceFor ({} : V1.Execution.Store H)) (NopFamily.function n).toLime)
  have hf : (mapped H n).store.funcs[0]? = some fi := rfl
  have he := h.callRef_wasm_inv_exact (vs := []) (a := 0) (fi := fi)
    (code := (NopFamily.function n).toLime.toCore) (by trivial) hf rfl
    (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl
  have hb : (NopFamily.function n).toLime.toCore.body = List.replicate n Silmaril.Wasm.Instr.nop := by
    simp [V1.Func.toLime_toCore, NopFamily.function, V1.Func.toCore,
      V1.Expr.toCore_eq_map, V1.Instr.toCore]
  have hframe : Frame.forCall fi.module [] (NopFamily.function n).toLime.toCore.locals = (mapped H n).frame := rfl
  rw [hb, hframe] at he
  simpa [config, mapped, Silmaril.Wasm.Execution.Runtime.Config.toCore,
    expression, Validation.Ty.length] using he

 theorem empty_label_exit {out : List Admin} (h : LabelExit 0 [] [] out) : out = [] := by
  generalize he : ([] : List Admin) = code at h
  cases h <;> simp_all

 theorem empty_frame_exit {H : Type} {s : Store H} {f : Frame} {out : List Admin}
    (h : FrameExit s f 0 [] out) : out = [] := by
  generalize he : ([] : List Admin) = code at h
  cases h <;> simp_all

 theorem body_zero {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n (.body 0)) d) : d = config H n .frameDone := by
  obtain ⟨s', f', code, hs, hd⟩ := Termination.frame_label_inv h
  rcases hs.label_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, he⟩
  · exact False.elim (not_step_vals (W := []) hi)
  · rw [empty_label_exit hx] at he
    cases he
    exact hd

 theorem frame_done {H : Type} {n : Nat} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n .frameDone) d) : d = config H n .done := by
  rcases h.frame_inv with ⟨_, _, _, hi, _⟩ | ⟨out, hx, hd⟩
  · exact False.elim (not_step_vals (W := []) hi)
  · rw [empty_frame_exit hx] at hd
    exact hd

 theorem descent {H : Type} {n : Nat} {p : Phase} {d : Config H}
    (h : Step .spec Reflection.targetHost (config H n p) d) :
    ∃ q, d = config H n q ∧ rank n q < rank n p := by
  cases p with
  | start => exact ⟨.invoke, start_successor h, by simp [rank]⟩
  | invoke => exact ⟨.body n, invoke_successor h, by simp [rank]⟩
  | body k =>
    cases k with
    | zero => exact ⟨.frameDone, body_zero h, by simp [rank]⟩
    | succ k => exact ⟨.body k, Termination.framed_nop h, by simp [rank]⟩
  | frameDone => exact ⟨.done, frame_done h, by simp [rank]⟩
  | done => exact False.elim (not_step_vals (W := []) h)

 theorem no_divergence (H : Type) (n : Nat) (p : Phase) :
    ¬ Diverges .spec Reflection.targetHost (config H n p) := by
  have aux : ∀ k p, rank n p = k → ¬ Diverges .spec Reflection.targetHost (config H n p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp hd
      obtain ⟨d, hs, hd⟩ := hd.unfold
      obtain ⟨q, hq, hr⟩ := descent hs
      rw [hq] at hd
      exact ih (rank n q) (by omega) q rfl hd
  exact aux (rank n p) p rfl

 theorem reachable {H : Type} {n : Nat} {c : Config H}
    (h : Steps .spec Reflection.targetHost (entry H n) c) :
    ∃ p, c = config H n p ∧ rank n p ≤ n+4 := by
  induction h with
  | refl => exact ⟨.start, rfl, Nat.le_refl _⟩
  | tail _ ht ih =>
    obtain ⟨p, rfl, hp⟩ := ih
    obtain ⟨q, hq, hr⟩ := descent ht
    exact ⟨q, hq, Nat.le_trans (Nat.le_of_lt hr) hp⟩

 theorem invoke_step (H : Type) (n : Nat) :
    Step .spec Reflection.targetHost (mapped H n) (config H n (.body n)) := by
  let fi : FuncInst H := Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
    (.wasm ⟨[], []⟩ (NopFamily.instanceFor ({} : V1.Execution.Store H)) (NopFamily.function n).toLime)
  have hs : Step .spec Reflection.targetHost (mapped H n)
      ⟨(mapped H n).store, (mapped H n).frame,
        [.frame Validation.Ty.nil.length (Frame.forCall fi.module [] (NopFamily.function n).toLime.toCore.locals)
          [.label Validation.Ty.nil.length [] (expression (NopFamily.function n).toLime.toCore.body)]]⟩ :=
    .callRefFunc (vs := []) (fi := fi) (code := (NopFamily.function n).toLime.toCore)
      (ps := .nil) (rs := .nil) (by trivial) rfl
      (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl
  exact invoke_successor hs ▸ hs

 theorem body_step (H : Type) (n k : Nat) : Step .spec Reflection.targetHost
    (config H n (.body (k+1))) (config H n (.body k)) := by
  apply Step.ctxtFrame
  apply Step.ctxtLabel
  cases k with
  | zero => exact .parametric .nop
  | succ k =>
    exact .ctxtInstrs (vs := []) (is := [.plain .nop])
      (rest := List.replicate (k+1) (.plain .nop)) (.parametric .nop) (.inr (by simp))

 theorem body_trace (H : Type) (n k : Nat) : Steps .spec Reflection.targetHost
    (config H n (.body k)) (config H n .done) := by
  induction k with
  | zero =>
    have h0 : Step .spec Reflection.targetHost (config H n (.body 0)) (config H n .frameDone) :=
      .ctxtFrame (.labelVals (vs := []))
    exact (Relation.ReflTransGen.single h0).trans
      (Relation.ReflTransGen.single (Step.frameVals (vs := []) rfl))
  | succ k ih => exact (Relation.ReflTransGen.single (body_step H n k)).trans ih

 theorem trace (H : Type) (n : Nat) :
    Entry.Finishes .spec Reflection.targetHost (entry H n) (config H n .done) coreResult :=
  ⟨(Relation.ReflTransGen.single (start_step H n)).trans
    ((Relation.ReflTransGen.single (invoke_step H n)).trans (body_trace H n n)), rfl⟩

 theorem mapped_code (H : Type) (n : Nat) : (mapped H n).code =
    [.ref (.func 0), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)] := rfl

 theorem result_phase {H : Type} {n : Nat} {p : Phase} {r : Result}
    (hc : (config H n p).code = r.toAdmin) : r = coreResult := by
  cases r with
  | values vs =>
    have hf := congrArg fnv hc
    cases p <;> simp [config, mapped_code, Result.toAdmin, fnv_vals, fnv, Admin.val?] at hf
    simpa [coreResult] using hf.symm
  | trap => cases p <;> simp_all [config, mapped_code, Result.toAdmin]
  | throw a => cases p <;> simp_all [config, mapped_code, Result.toAdmin]

 theorem result_iff (H : Type) (n : Nat) (r : Result) :
    (∃ d, Entry.Finishes .spec Reflection.targetHost (entry H n) d r) ↔ r = coreResult := by
  constructor
  · rintro ⟨d, hs, hc⟩
    obtain ⟨p, rfl, _⟩ := reachable hs
    exact result_phase hc
  · rintro rfl
    exact ⟨_, trace H n⟩

 theorem behaviour_iff (H : Type) (n : Nat) (b : Behaviour Val) :
    b ∈ behavioursOf .spec Reflection.targetHost (entry H n) ↔ b = observation := by
  constructor
  · rintro (⟨d, r, hs, hc, hb⟩ | ⟨_, hd⟩)
    · have hr := (result_iff H n r).mp ⟨d, hs, hc⟩
      subst r
      exact hb
    · exact False.elim (no_divergence H n .start hd)
  · rintro rfl
    exact .inl ⟨_, coreResult, (trace H n).1, (trace H n).2, rfl⟩

 theorem behaviours_eq (H : Type) (n : Nat) :
    behavioursOf .spec Reflection.targetHost (entry H n) = {observation} := by
  ext b
  exact behaviour_iff H n b

 theorem instantiated_behaviours {H : Type} {n : Nat} {c : Config H}
    (h : Instantiate .spec Reflection.targetHost {} (source n) [] c) :
    behavioursOf .spec Reflection.targetHost c = {observation} := by
  rw [instantiate_inv h]
  exact behaviours_eq H n

 theorem native_result_iff (H : Type) (n : Nat) (r : Silmaril.Wasm.Execution.Runtime.Result) :
    (∃ d, Entry.Finishes .spec Reflection.targetHost (entry H n) d r.toCore) ↔
      V1.Execution.Instantiation Silmaril.Wasm.Execution.Runtime.noHostCalls ({} : V1.Execution.Store H)
        (NopFamily.sourceModule n) [] (NopFamily.prepared ({} : V1.Execution.Store H) n).store
        (NopFamily.prepared ({} : V1.Execution.Store H) n).module r := by
  rw [result_iff, FamilyInversion.instantiation_iff]
  simp only [true_and]
  cases r <;> simp [Silmaril.Wasm.Execution.Runtime.Result.toCore, coreResult]
end Silmaril.Wasm.V1.SOS.Success.Proofs
