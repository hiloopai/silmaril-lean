module

public import Silmaril.Machine.Ghidra.Backends.Codec.Observation.Defs
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.Observation.Packet

/-! The interpreter preserves the caller's stack pointer. With its layout
guard this pins the mask address to the first byte of scratch. -/

namespace Silmaril.Machine.Ghidra.Backends.Codec.Observation.Proofs

open Varint.Codec

public theorem scratch_region (l : Layout) (r : Regs) (s : State) (k : Kind)
    (valid : l.valid = true) (stack : r.rsp = l.rsp) :
    region l s k (address r) 1 =
      if s.base ≤ l.scratch ∧ l.scratch < s.base + s.bytes.size then .ok .scratch
      else .error (.bounds k l.scratch 1) := by
  rw [address_eq valid stack]
  simp only [Layout.valid, disjoint, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at valid
  have b : ¬ (l.buffer ≤ l.scratch ∧ l.scratch < l.buffer + 9) := by omega
  have o : ¬ (l.result ≤ l.scratch ∧ l.scratch < l.result + 8) := by omega
  have sp : l.scratch + 1 ≤ l.rsp := by unfold Layout.scratch; omega
  simp only [region, Bool.and_eq_true, decide_eq_true_eq, b, o, Nat.le_refl, sp,
    and_self, ↓reduceIte, Nat.add_one_le_iff]
  rfl

private theorem write_preserves (w u : Scratch) (dst : Varnode) (v : Nat)
    (h : w.write dst v = .ok u) : u.regs.rsp = w.regs.rsp := by
  cases dst <;> simp [Scratch.write] at h
  all_goals first | (subst u; rfl) | (split at h <;> simp_all; subst u; rfl)

private def preserves (sp : Nat) : Except Fault Flow → Prop
  | .ok f => (unpack f).2.1.rsp = sp
  | .error _ => True

private theorem bind_preserves {α : Type} (m : Except Fault α) (f : α → Except Fault Flow)
    (sp : Nat) (h : ∀ x, preserves sp (f x)) : preserves sp (m >>= f) := by
  cases m with
  | error _ => trivial
  | ok x => exact h x

private theorem write_then (w : Scratch) (dst : Varnode) (v : Nat)
    (f : Scratch → Except Fault Flow) (h : ∀ u, preserves u.regs.rsp (f u)) :
    preserves w.regs.rsp (w.write dst v >>= f) := by
  cases hw : w.write dst v with
  | error _ => trivial
  | ok u =>
    rw [← write_preserves _ _ _ _ hw]
    exact h u

private theorem ops_stack (l : Layout) (dst : Nat) (ops : List Op) (w : Scratch) (s : State) :
    preserves w.regs.rsp (executeOps l dst ops w s) := by
  induction ops generalizing w s with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | unary | binary =>
      simp only [executeOps]
      split
      · apply bind_preserves; intro _
        first | apply write_then | (apply bind_preserves; intro _; apply write_then)
        exact fun _ => ih _ _
      · trivial
    | LOAD_RAM =>
      simp only [executeOps]
      split
      · apply bind_preserves; intro _
        apply bind_preserves; rintro ⟨v, t⟩
        apply write_then
        exact fun _ => ih _ _
      · trivial
    | STORE_RAM =>
      simp only [executeOps]
      split
      · repeat' (apply bind_preserves; intro _)
        exact ih _ _
      · trivial
    | CBRANCH =>
      cases rest with
      | cons => trivial
      | nil =>
        simp only [executeOps]
        split
        · apply bind_preserves; intro _; rfl
        · trivial
    | BRANCH => cases rest <;> first | rfl | trivial
    | RETURN => trivial

private theorem step_stack (p : List Instr) (l : Layout) (pc : Nat) (t u : Snapshot)
    (dst : Option Nat) (h : sourceStep p l pc t = .ok (dst, u)) : u.1.rsp = t.1.rsp := by
  unfold sourceStep at h
  split at h
  · contradiction
  · rename_i i _
    have ok : preserves t.1.rsp (i.step l t.1 t.2) := by
      unfold Instr.step
      split
      · rfl
      · exact ops_stack l _ _ ⟨t.1, []⟩ t.2
    cases out : i.step l t.1 t.2 <;> simp [out, Except.map] at h
    simpa [out, preserves, h] using ok

private theorem walk_stack (p : List Instr) (l : Layout) (n pc : Nat) (t : Snapshot) :
    ∀ row ∈ (walk (sourceStep p l) .exhausted n pc t).trace, row.2.1.rsp = t.1.rsp := by
  induction n generalizing pc t with
  | zero => simp [walk]
  | succ n ih =>
    simp only [walk]
    cases hx : sourceStep p l pc t with
    | error => simp
    | ok flow =>
      obtain ⟨dst, u⟩ := flow
      have same := step_stack p l pc t u dst hx
      cases dst with
      | none => simpa using same
      | some next =>
        intro row mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact same
        · exact (ih next u row tail).trans same

public theorem stack_invariant (p : List Instr) (entry : Entry) (l : Layout) (x : UInt64)
    (s : State) (n : Nat) (row : Nat × Snapshot) (h : row ∈ (source p entry l x s n).trace) :
    l.valid = true ∧ row.2.1.rsp = l.rsp := by
  simp only [source, call] at h
  split at h
  · rename_i valid
    exact ⟨valid, walk_stack _ _ _ _ _ row h⟩
  · simp at h

end Silmaril.Machine.Ghidra.Backends.Codec.Observation.Proofs
