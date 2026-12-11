module

public import Silmaril.Process.LPS.Machines.MaurerPGA.Defs
public import Silmaril.Semantics.ITree.Thms

public section

namespace Silmaril.Proofs.Process.LPS.Machines.MaurerPGA

open Silmaril.Process.LPS
open Silmaril.Process.LPS.Machines.MaurerPGA
open Silmaril.Elgot.ITree (out Visible vis ret diverge out_vis)
open Silmaril.Semantics.PGA (BoolEvent)

theorem address_toNat (p : Placement) (a : Addr) :
    (p.address a).toNat = (p.page a.1).val * 4096 + a.2.val := by
  have hp := (p.page a.1).isLt
  have ha := a.2.isLt
  simp only [Placement.address, BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  omega

private theorem page_injective (p : Placement) : Function.Injective p.page := by
  intro a b eq
  cases a <;> cases b
  · rfl
  · exact (p.disjoint eq).elim
  · exact (p.disjoint eq.symm).elim
  · rfl

private theorem address_injective (p : Placement) : Function.Injective p.address := by
  intro a b eq
  have same := congrArg BitVec.toNat eq
  simp only [address_toNat] at same
  have ha := a.2.isLt
  have hb := b.2.isLt
  exact Prod.ext (page_injective p (Fin.ext (by omega))) (Fin.ext (by omega))

theorem decode_address (p : Placement) (a : Addr) : p.decode (p.address a) = some a := by
  have h : ∃ b, p.address b = p.address a := ⟨a, rfl⟩
  unfold Placement.decode
  rw [dite_eq_left h]
  exact congrArg some (address_injective p (Classical.choose_spec h))

theorem address_shift (p q : Placement) (a : Addr) :
    (q.address a).toNat + (p.base a.1).toNat = (p.address a).toNat + (q.base a.1).toNat := by
  have base_toNat (r : Placement) : (r.base a.1).toNat = (r.page a.1).val * 4096 := by
    have hp := (r.page a.1).isLt
    simp only [Placement.base, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  rw [address_toNat, address_toNat, base_toNat, base_toNat]
  omega

theorem read_address (s : State) (a : Addr) :
    readByte s (s.placement.address a) = s.logical.bytes a := by
  simp [readByte, decode_address]

theorem effect_roundtrip (p : Placement) (e : Effect) : Effect.decode p (e.flatten p) = e := by
  rcases e with ⟨ret, writes, zeros, unmaps, copies, copyins⟩
  have pair (V : Type) (xs : List (Addr × V)) :
      (xs.map (fun (a, v) => (p.address a, v))).filterMap
        (fun (w, v) => (p.decode w).map (·, v)) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rcases x with ⟨a, v⟩; simp [decode_address]
  have copy : (copies.map (fun (src, dst, n) => (⟨p.address src, p.address dst, n⟩ : MemCopy))).filterMap
      (fun c => do
        let src ← p.decode c.src
        let dst ← p.decode c.dst
        return (src, dst, c.len)) = copies := by
    induction copies with
    | nil => rfl
    | cons x xs ih => rcases x with ⟨src, dst, n⟩; simp [decode_address]
  simp only [Effect.decode, Effect.flatten, pair, copy]

theorem apply_relocate (s : State) (q : Placement) (e : Effect) :
    applyEffect (s.relocate q) (e.flatten q) =
      (applyEffect s (e.flatten s.placement)).relocate q := by
  simp only [applyEffect, State.relocate, effect_roundtrip]

theorem step_relocate (s : State) (q : Placement) :
    step (s.relocate q) = relocateResult s.placement q (step s) := by
  unfold step State.relocate
  cases logicalStep s.logical s.cursor s.pending with
  | fault => rfl
  | unmodeled => rfl
  | ok result =>
    rcases result with ⟨after, cursor, pending, accesses⟩
    simp only [projectStep, relocateResult, List.map_map, Function.comp_def, decode_address,
      Option.map_some, Option.getD_some]
    rfl

theorem logicalStep_vis (s : Logical) (a : Action) (next : Bool → Thread) :
    logicalStep s (cursorEquiv (vis (.action a) next)) none = actionStep s a next := by
  simp [logicalStep, out_vis]

theorem logicalStep_ret (s : Logical) (a : PUnit) :
    logicalStep s (cursorEquiv (ret a)) none = .fault := by
  simp [logicalStep, Equiv.symm_apply_apply]

theorem logicalStep_diverge (s : Logical) :
    logicalStep s (cursorEquiv diverge) none = .ok (s, cursorEquiv diverge, none, []) := by
  simp [logicalStep, Equiv.symm_apply_apply]

end Silmaril.Proofs.Process.LPS.Machines.MaurerPGA
