module
public import Silmaril.Wasm.V1.SOS.SequentialRaw.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs
open Silmaril.Wasm.Execution.Core Silmaril.Wasm.SingleThreaded.Det

def busy (b : Bool) (tail : List Admin) : List Admin := if b then invoke ++ tail else call :: tail

 theorem no_busy_exit (p : List Val) (b : Bool) (tail : List Admin) {out : List Admin}
    (h : LabelExit 0 [] (vals p ++ busy b tail) out) : False := by
  generalize he : vals p ++ busy b tail = code at h
  cases h with
  | returnCall hc =>
    simp only [List.append_assoc, List.singleton_append] at he
    have hf := congrArg fnv he
    rw [fnv_vals_append, fnv_vals_append, fnv_cons_of_none (IsReturnCallRef.val_none hc)] at hf
    cases b <;> simp [busy, invoke, SequentialStart.invoke, call, SequentialStart.call, fnv, Admin.val?] at hf <;>
      obtain ⟨_, hec, _⟩ := hf <;> rw [← hec] at hc <;> exact hc
  | _ =>
    have hf := congrArg fnv he
    cases b <;> simp [busy, invoke, SequentialStart.invoke, call, SequentialStart.call,
      fnv_vals_append, fnv_vals, fnv, Admin.val?] at hf

 theorem trap_label_exit {w : List Val} {out : List Admin}
    (h : LabelExit 0 [] (vals w ++ [.trap]) out) : w = [] ∧ out = [.trap] := by
  generalize he : vals w ++ [.trap] = code at h
  cases h with
  | trap =>
    have hl := congrArg List.length he
    simp [vals] at hl
    cases w with
    | nil => exact ⟨rfl, rfl⟩
    | cons v vs => simp at hl
  | returnCall hc =>
    have hf := congrArg fnv he
    simp only [List.append_assoc, List.singleton_append] at hf
    rw [fnv_vals_append, fnv_vals_append, fnv_cons_of_none (IsReturnCallRef.val_none hc)] at hf
    simp [fnv, Admin.val?] at hf
    obtain ⟨_, hec, _⟩ := hf
    rw [← hec] at hc
    exact False.elim hc
  | _ =>
    have hf := congrArg fnv he
    simp [fnv_vals_append, fnv_vals, fnv, Admin.val?] at hf

 theorem busy_inv {host : HostSemantics Unit} {s : Store Unit} {p : List Val} {b : Bool}
    {tail : List Admin} {d : Config Unit}
    (h : Step .spec host (wrap s (vals p ++ busy b tail)) d) :
    ∃ s' f' code, Step .spec host ⟨s, frame, vals p ++ busy b tail⟩ ⟨s', f', code⟩ ∧
      d = ⟨s', frame, [.frame 0 f' [.label 0 [] code]]⟩ := by
  obtain ⟨s', f', code, hs, hd⟩ := Termination.frame_label_inv h
  rcases hs.label_inv with ⟨_, _, _, hi, he⟩ | ⟨out, hx, _⟩
  · cases he; exact ⟨_, _, _, hi, hd⟩
  · exact False.elim (no_busy_exit p b tail hx)
end Silmaril.Wasm.V1.SOS.SequentialRaw.Proofs
