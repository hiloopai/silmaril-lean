module

public import Silmaril.Machine.Ghidra.Backends.Codec.Observation.Defs
import Silmaril.Proofs.Machine.Ghidra.Backends.Codec.Observation.Compose

/-! The get routine's edges stay above the mask, independently of register
or memory values. The image check includes both conditional successors. -/

namespace Silmaril.Machine.Ghidra.Backends.Codec.Observation.Proofs

open Varint.Codec

private def highEdge : Op → Bool
  | .BRANCH dst | .CBRANCH dst _ => decide (272 ≤ dst)
  | _ => true

private def closed (i : Instr) : Bool :=
  i.pc < 272 || i.ops.all highEdge

set_option maxRecDepth 4096 in
private theorem image_closed : code.all closed = true := rfl

private def stays : Except Fault Flow → Prop
  | .ok (.next dst ..) => 272 ≤ dst
  | _ => True

private theorem bind_stays {α : Type} (m : Except Fault α) (f : α → Except Fault Flow)
    (h : ∀ x, stays (f x)) : stays (m >>= f) := by
  cases m with
  | error _ => trivial
  | ok x => exact h x

private theorem high_ops (l : Layout) (dst : Nat) (hd : 272 ≤ dst) (ops : List Op)
    (he : ops.all highEdge = true) (w : Scratch) (s : State) :
    stays (executeOps l dst ops w s) := by
  induction ops generalizing w s with
  | nil => exact hd
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at he
    cases op with
    | unary | binary | STORE_RAM =>
      simp only [executeOps]
      split
      · repeat' (apply bind_stays; intro _)
        exact ih he.2 _ _
      · trivial
    | LOAD_RAM =>
      simp only [executeOps]
      split
      · apply bind_stays; intro _
        apply bind_stays; rintro ⟨v, t⟩
        apply bind_stays; intro _
        exact ih he.2 _ _
      · trivial
    | CBRANCH target c =>
      cases rest with
      | cons => trivial
      | nil =>
        simp only [executeOps]
        split
        · apply bind_stays; intro x
          change 272 ≤ if x = 0 then dst else target
          split
          · exact hd
          · exact of_decide_eq_true he.1
        · trivial
    | BRANCH target =>
      cases rest with
      | nil =>
        change 272 ≤ target
        exact of_decide_eq_true he.1
      | cons => trivial
    | RETURN => trivial

private theorem high_step (l : Layout) (i : Instr) (hi : i ∈ code)
    (high : 272 ≤ i.pc) (t : Snapshot) : stays (i.step l t.1 t.2) := by
  have he := List.all_eq_true.mp image_closed i hi
  simp [closed, Nat.not_lt.mpr high] at he
  unfold Instr.step
  split
  · trivial
  · exact high_ops l _ (by omega) _ (List.all_eq_true.mpr he) _ _

private theorem high_next (l : Layout) (pc dst : Nat) (t u : Snapshot) (high : 272 ≤ pc)
    (h : sourceStep code l pc t = .ok (some dst, u)) : 272 ≤ dst := by
  unfold sourceStep at h
  cases found : code.find? (·.pc == pc) with
  | none => simp [found] at h
  | some i =>
    have yes := List.find?_some found
    have eq : i.pc = pc := eq_of_beq yes
    have hs := high_step l i (List.mem_of_find?_eq_some found) (eq ▸ high) t
    cases out : i.step l t.1 t.2 with
    | error => simp [found, out, Except.map] at h
    | ok f =>
      cases f <;> simp [found, out, Except.map, unpack] at h
      simpa [out, stays, h.1] using hs

private theorem high_walk (l : Layout) (n pc : Nat) (t : Snapshot) (high : 272 ≤ pc) :
    walk (sourceStep savedCode l) .exhausted n pc t =
      walk (sourceStep code l) .exhausted n pc t := by
  induction n generalizing pc t with
  | zero => rfl
  | succ n ih =>
    simp only [walk, unchanged l pc t (by omega)]
    cases hx : sourceStep code l pc t with
    | error => rfl
    | ok flow =>
      obtain ⟨dst, u⟩ := flow
      cases dst with
      | none => rfl
      | some next => simp only [ih next u (high_next l pc next t u high hx)]

public theorem get_intact (l : Layout) (x : UInt64) (s : State) (n : Nat) :
    source savedCode .get l x s n = source code .get l x s n := by
  simp only [source, call]
  split
  · exact high_walk l n 272 _ (by decide)
  · rfl

end Silmaril.Machine.Ghidra.Backends.Codec.Observation.Proofs
