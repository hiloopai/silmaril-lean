module
public import Silmaril.Wasm.V1.SOS.SequentialStart.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialStart.Proofs
open Silmaril.Wasm.Execution.Core Silmaril.Wasm.SingleThreaded.Det

 def busy (b : Bool) (tail : List Admin) : List Admin := if b then invoke ++ tail else call :: tail

 theorem no_busy_exit (b : Bool) (tail : List Admin) {out : List Admin}
    (h : LabelExit 0 [] (busy b tail) out) : False := by
  generalize he : busy b tail = code at h
  cases h with
  | returnCall hc =>
    simp only [List.append_assoc, List.singleton_append] at he
    have hf := congrArg fnv he
    rw [fnv_vals_append, fnv_cons_of_none (IsReturnCallRef.val_none hc)] at hf
    cases b <;> simp [busy, invoke, call, fnv, Admin.val?] at hf <;>
      obtain ⟨_, hec, _⟩ := hf <;> rw [← hec] at hc <;> exact hc
  | _ =>
    have hf := congrArg fnv he
    cases b <;> simp [busy, invoke, call, fnv_vals_append, fnv_vals, fnv, Admin.val?] at hf

 theorem no_trap_tail_exit {out : List Admin} (h : LabelExit 0 [] [.trap, call] out) : False := by
  generalize he : ([.trap, call] : List Admin) = code at h
  cases h with
  | returnCall hc =>
    simp only [List.append_assoc, List.singleton_append] at he
    have hf := congrArg fnv he
    rw [fnv_vals_append, fnv_cons_of_none (IsReturnCallRef.val_none hc)] at hf
    simp [fnv, Admin.val?] at hf
    obtain ⟨_, hec, _⟩ := hf
    rw [← hec] at hc
    exact hc
  | _ =>
    have hf := congrArg fnv he
    simp [call, fnv_vals_append, fnv_vals, fnv, Admin.val?] at hf

 theorem trap_tail_inv {host : HostSemantics Unit} {s : Store Unit} {f : Frame} {d : Config Unit}
    (h : Step .spec host ⟨s, f, [.trap, call]⟩ d) : d = ⟨s, f, [.trap]⟩ := by
  obtain ⟨sd, fd, code⟩ := d
  have hs := Sim.Step.split_head (vs := []) (a := .trap) (es := [call]) rfl h
  rcases hs with ⟨ws, us, is, hv, hi, he⟩ | ⟨_, rfl, rfl, ws, us, r, r', hv, hr, hn, he⟩ | ⟨he, _⟩
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv.symm
    exact False.elim (Step.trap_stuck hi)
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hv.symm
    cases r with
    | nil => simp at hn
    | cons a rs =>
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨_, hz⟩ := hr
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hz.symm
      cases he
      rfl
  · cases he
end Silmaril.Wasm.V1.SOS.SequentialStart.Proofs
