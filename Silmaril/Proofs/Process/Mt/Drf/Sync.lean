module

public import Silmaril.Process.Mt.Drf.Sync.Defs
public import Silmaril.Process.Mt.Prim.Defs

/-!
# DRF-SC corrected statements: premises of the standard primitives (proofs)

The header is `Silmaril/Process/Mt/Drf/Sync/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.Sync

open Silmaril.Process.Mt
open Silmaril.Process.Mt.Prim

variable {γ : Type}

theorem rmw_ghost {n : Nat} {f : Nat → List Silmaril.X86.Word → Option Nat × Nat} {t args}
    {sh sh2 : Sh γ} {ret} (h : (rmw (γ := γ) n f).post t args sh ret sh2) : sh2.g = sh.g :=
  let ⟨_, _, _, _, hg, _⟩ := h; hg

theorem std_ghost (x : Std) {t args} {sh sh2 : Sh γ} {ret}
    (h : (x.spec (γ := γ)).post t args sh ret sh2) : sh2.g = sh.g := by
  cases x with
  | fence => obtain ⟨-, rfl⟩ := h; rfl
  | load n => exact rmw_ghost h
  | store n => exact rmw_ghost h
  | xchg n => exact rmw_ghost h
  | cas n => exact rmw_ghost h
  | fadd n => exact rmw_ghost h
  | mutexLock => exact h.2.2.2.1
  | mutexTrylock =>
    rcases h with ⟨-, -, -, hg, -⟩ | ⟨-, -, rfl⟩
    exacts [hg, rfl]
  | mutexUnlock => exact h.2.2.1
  | recLock => rcases h.2 with ⟨-, -, hg, -⟩ | ⟨-, -, -, hg, -⟩ <;> exact hg
  | recUnlock => obtain ⟨-, -, -, -, hg, -⟩ := h; exact hg
  | mpscPush => exact h.2.2.1
  | mpscTakeAll => exact rmw_ghost h

theorem table_primGhost : PrimGhost (table : PrimTable γ) := by
  intro p sp hp t args sh ret sh2 h
  simp only [table, Option.map_eq_some_iff] at hp
  obtain ⟨x, -, rfl⟩ := hp
  exact std_ghost x h

end Silmaril.Proofs.Process.Mt.Sync
