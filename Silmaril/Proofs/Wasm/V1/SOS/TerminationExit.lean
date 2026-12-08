module
public import Silmaril.Wasm.V1.SOS.Termination.Defs
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.Termination.Proofs
open Silmaril.Wasm.Execution.Core Silmaril.Wasm.SingleThreaded.Det

def Quiet : Admin → Prop
  | .plain .nop | .plain .unreachable | .label _ _ _ => True
  | _ => False

 theorem quiet_none {a : Admin} (ha : Quiet a) : a.val? = none := by
  cases a <;> simp_all [Quiet, Admin.val?]
  split at ha <;> simp_all

 theorem prefix_eq {a b : Admin} {tail rest : List Admin} {vs : List Val}
    (ha : a.val? = none) (hb : b.val? = none)
    (he : a :: tail = vals vs ++ b :: rest) : vs = [] ∧ a = b ∧ tail = rest := by
  have hf := congrArg fnv he
  rw [fnv_cons_of_none ha, fnv_vals_append, fnv_cons_of_none hb] at hf
  simp only [Prod.mk.injEq, List.append_nil, List.cons.injEq] at hf
  exact ⟨hf.1.symm, hf.2⟩

 theorem quiet_not_vals {a : Admin} {tail : List Admin} {vs : List Val}
    (ha : Quiet a) (he : a :: tail = vals vs) : False := by
  have hv : a ∈ vals vs := he ▸ List.mem_cons_self
  exact mem_vals hv (quiet_none ha)

 theorem quiet_label_exit {a : Admin} {tail out : List Admin} {n : Nat} {cont : List Silmaril.Wasm.Instr}
    (ha : Quiet a) (h : LabelExit n cont (a :: tail) out) : False := by
  generalize he : a :: tail = code at h
  cases h with
  | vals vs => exact quiet_not_vals ha he
  | brZero hl hn =>
    simp only [List.append_assoc, ← vals_append] at he
    obtain ⟨_, rfl, _⟩ := prefix_eq (quiet_none ha) rfl he
    exact ha
  | brSucc hl =>
    obtain ⟨_, rfl, _⟩ := prefix_eq (quiet_none ha) rfl (by simpa only [List.append_assoc, List.singleton_append] using he)
    exact ha
  | ret =>
    obtain ⟨_, rfl, _⟩ := prefix_eq (quiet_none ha) rfl (by simpa only [List.append_assoc, List.singleton_append] using he)
    exact ha
  | returnCall hc =>
    obtain ⟨_, rfl, _⟩ := prefix_eq (quiet_none ha) (IsReturnCallRef.val_none hc)
      (by simpa only [List.append_assoc, List.singleton_append] using he)
    cases a <;> simp_all [Quiet, Admin.IsReturnCallRef]
    split at ha <;> simp_all
  | throw a => cases he; exact ha
  | trap => cases he; exact ha

 theorem quiet_frame_exit {H : Type} {s : Store H} {f : Frame} {a : Admin} {tail out : List Admin} {n : Nat}
    (ha : Quiet a) (h : FrameExit s f n (a :: tail) out) : False := by
  generalize he : a :: tail = code at h
  cases h with
  | vals hn => exact quiet_not_vals ha he
  | ret hn =>
    simp only [List.append_assoc, ← vals_append] at he
    obtain ⟨_, rfl, _⟩ := prefix_eq (quiet_none ha) rfl he
    exact ha
  | trap => cases he; exact ha
  | throw a => cases he; exact ha
  | returnCallNull hc =>
    have hh := congrArg fnv he
    rw [fnv_cons_of_none (quiet_none ha)] at hh
    simp [fnv_vals_append, fnv, Admin.val?] at hh
  | returnCallAddr hc hf he' hn =>
    have hh := congrArg fnv he
    rw [fnv_cons_of_none (quiet_none ha)] at hh
    simp [fnv_vals_append, fnv, Admin.val?] at hh

 theorem trap_label_exit {n : Nat} {cont : List Silmaril.Wasm.Instr} {out : List Admin}
    (h : LabelExit n cont [.trap] out) : out = [.trap] := by
  generalize he : [Admin.trap] = code at h
  cases h with
  | vals vs => exact False.elim (mem_vals (he ▸ List.mem_cons_self) rfl)
  | brZero hl hn =>
    simp only [List.append_assoc, ← vals_append] at he
    obtain ⟨_, he, _⟩ := prefix_eq rfl rfl he
    cases he
  | brSucc hl =>
    obtain ⟨_, he, _⟩ := prefix_eq rfl rfl (by simpa only [List.append_assoc, List.singleton_append] using he)
    cases he
  | ret =>
    obtain ⟨_, he, _⟩ := prefix_eq rfl rfl (by simpa only [List.append_assoc, List.singleton_append] using he)
    cases he
  | returnCall hc =>
    obtain ⟨_, he, _⟩ := prefix_eq rfl (IsReturnCallRef.val_none hc)
      (by simpa only [List.append_assoc, List.singleton_append] using he)
    simp_all [Admin.IsReturnCallRef]
  | throw a => cases he
  | trap => rfl

 theorem trap_frame_exit {H : Type} {s : Store H} {f : Frame} {n : Nat} {out : List Admin}
    (h : FrameExit s f n [.trap] out) : out = [.trap] := by
  generalize he : [Admin.trap] = code at h
  cases h with
  | vals hn => exact False.elim (mem_vals (he ▸ List.mem_cons_self) rfl)
  | ret hn =>
    simp only [List.append_assoc, ← vals_append] at he
    obtain ⟨_, he, _⟩ := prefix_eq rfl rfl he
    cases he
  | trap => rfl
  | throw a => cases he
  | returnCallNull hc =>
    have hh := congrArg fnv he
    simp [fnv_vals_append, fnv, Admin.val?] at hh
  | returnCallAddr hc hf he' hn =>
    have hh := congrArg fnv he
    simp [fnv_vals_append, fnv, Admin.val?] at hh
end Silmaril.Wasm.V1.SOS.Termination.Proofs
