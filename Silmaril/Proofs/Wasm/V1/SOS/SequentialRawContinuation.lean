module
public import Silmaril.Wasm.V1.SOS.SequentialRaw.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs
open Silmaril.Wasm.Execution.Core Silmaril.Wasm.SingleThreaded.Det

def genericInvoke (a : Nat) : List Admin := [.ref (.func a), .callRefType (V1.FuncType.toDefType ⟨[], []⟩)]
def genericBusy (b : Bool) (x : FuncIdx) (a : Nat) (tail : List Admin) :=
  if b then genericInvoke a ++ tail else .plain (.call x) :: tail

theorem generic_no_busy_exit (p : List Val) (b : Bool) (x : FuncIdx) (a : Nat) (tail : List Admin) {out : List Admin}
    (h : LabelExit 0 [] (vals p ++ genericBusy b x a tail) out) : False := by
  generalize he : vals p ++ genericBusy b x a tail = code at h
  cases h with
  | returnCall hc =>
    simp only [List.append_assoc, List.singleton_append] at he
    have hf := congrArg fnv he
    rw [fnv_vals_append, fnv_vals_append, fnv_cons_of_none (IsReturnCallRef.val_none hc)] at hf
    cases b <;> simp [genericBusy, genericInvoke, fnv, Admin.val?] at hf <;>
      obtain ⟨_, hec, _⟩ := hf <;> rw [← hec] at hc <;> exact hc
  | _ =>
    have hf := congrArg fnv he
    cases b <;> simp [genericBusy, genericInvoke, fnv_vals_append, fnv_vals, fnv, Admin.val?] at hf

theorem generic_busy_inv {H : Type} {host : HostSemantics H} {s : Store H} {f : Frame}
    {p : List Val} {b : Bool} {x : FuncIdx} {a : Nat} {tail : List Admin} {d : Config H}
    (h : Step .spec host ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ genericBusy b x a tail)]]⟩ d) :
    ∃ s' f' code, Step .spec host ⟨s, f, vals p ++ genericBusy b x a tail⟩ ⟨s', f', code⟩ ∧
      d = ⟨s', f, [.frame 0 f' [.label 0 [] code]]⟩ := by
  obtain ⟨s', f', code, hs, hd⟩ := Termination.frame_label_inv h
  rcases hs.label_inv with ⟨_, _, _, hi, he⟩ | ⟨out, hx, _⟩
  · cases he; exact ⟨_, _, _, hi, hd⟩
  · exact False.elim (generic_no_busy_exit p b x a tail hx)

theorem generic_call_inv {H : Type} {host : HostSemantics H} (s : Store H) (f : Frame)
    (p : List Val) (tail : List Admin) (x : FuncIdx) (a : Nat) (hh : H)
    (hm : f.module.funcs[x.toNat]? = some a)
    (hf : s.funcs[a]? = some (Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.host ⟨[], []⟩ hh : Silmaril.Wasm.Execution.Runtime.FuncInst Lime1.Func H))) {d : Config H}
    (h : Step .spec host ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ .plain (.call x) :: tail)]]⟩ d) :
    d = ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ (genericInvoke a ++ tail))]]⟩ := by
  obtain ⟨t, g, code, hi, hd⟩ := generic_busy_inv (b := false) (a := a) h
  obtain ⟨a', fi, hm', hf', he⟩ := hi.call_vals_inv_seq
  rw [hm] at hm'
  cases Option.some.inj hm'
  rw [hf] at hf'
  cases hf'
  cases he
  simpa [genericInvoke, Silmaril.Wasm.Execution.Runtime.FuncInst.toCore] using hd

theorem generic_host_inv {H : Type} {host : HostSemantics H} (s : Store H) (f : Frame)
    (p : List Val) (tail : List Admin) (a : Nat) (hh : H)
    (hf : s.funcs[a]? = some (Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.host ⟨[], []⟩ hh : Silmaril.Wasm.Execution.Runtime.FuncInst Lime1.Func H))) {d : Config H}
    (h : Step .spec host ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ (genericInvoke a ++ tail))]]⟩ d) :
    (∃ t r, host hh s [] (.returned t r) ∧ d = ⟨t, f, [.frame 0 f [.label 0 [] (vals p ++ (r.toAdmin ++ tail))]]⟩) ∨
    (host hh s [] .diverged ∧ d = ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ (genericInvoke a ++ tail))]]⟩) := by
  obtain ⟨t, g, code, hi, hd⟩ := generic_busy_inv (b := true) (x := ⟨0⟩) h
  obtain ⟨vs₁, vs₂, ps, rs, hv, he, hn, ho⟩ := hi.callRef_host_inv_seq (vs := p) (a := a)
    (hh := hh) (by trivial) hf rfl
  have hx := Validation.Expand.iff.mp he
  change (V1.FuncType.toDefType ⟨[], []⟩).expand? = some (.func ps rs) at hx
  rw [V1.FuncType.toDefType_expand] at hx
  cases hx
  have hz : vs₂ = [] := by
    change vs₂.length = 0 at hn
    simpa using hn
  subst vs₂
  simp only [List.append_nil] at hv
  subst vs₁
  rcases ho with ⟨t, r, hh, he⟩ | ⟨hh, he⟩
  · cases he
    exact .inl ⟨t, r, hh, by simpa [List.append_assoc] using hd⟩
  · cases he
    exact .inr ⟨hh, by simpa [genericInvoke, vals, List.append_assoc] using hd⟩

theorem generic_host_return {H : Type} {host : HostSemantics H} (s t : Store H) (f : Frame)
    (p : List Val) (tail : List Admin) (a : Nat) (hh : H) (r : Result)
    (hf : s.funcs[a]? = some (Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.host ⟨[], []⟩ hh : Silmaril.Wasm.Execution.Runtime.FuncInst Lime1.Func H)))
    (ho : host hh s [] (.returned t r)) :
    Step .spec host ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ (genericInvoke a ++ tail))]]⟩
      ⟨t, f, [.frame 0 f [.label 0 [] (vals p ++ (r.toAdmin ++ tail))]]⟩ := by
  have hb : Step .spec host ⟨s, f, genericInvoke a⟩ ⟨t, f, r.toAdmin⟩ :=
    .callRefHost (vs := []) (ps := .nil) (rs := .nil) (by trivial) hf
      (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl ho
  exact .ctxtFrame (.ctxtLabel (Sim.Step.vals_left (Sim.Step.append_right hb tail) p))

theorem generic_host_div {H : Type} {host : HostSemantics H} (s : Store H) (f : Frame)
    (p : List Val) (tail : List Admin) (a : Nat) (hh : H)
    (hf : s.funcs[a]? = some (Silmaril.Wasm.Execution.Runtime.FuncInst.toCore
      (.host ⟨[], []⟩ hh : Silmaril.Wasm.Execution.Runtime.FuncInst Lime1.Func H)))
    (ho : host hh s [] .diverged) :
    Step .spec host ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ (genericInvoke a ++ tail))]]⟩
      ⟨s, f, [.frame 0 f [.label 0 [] (vals p ++ (genericInvoke a ++ tail))]]⟩ := by
  have hb : Step .spec host ⟨s, f, genericInvoke a⟩ ⟨s, f, genericInvoke a⟩ :=
    .callRefHostDiv (vs := []) (ps := .nil) (rs := .nil) (by trivial) hf
      (Validation.Expand.iff.mpr (V1.FuncType.toDefType_expand ⟨[], []⟩)) rfl rfl ho
  exact .ctxtFrame (.ctxtLabel (Sim.Step.vals_left (Sim.Step.append_right hb tail) p))
end Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs
