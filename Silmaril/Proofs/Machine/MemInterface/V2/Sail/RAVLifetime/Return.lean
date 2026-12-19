module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Native

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
open _root_.SSA Designated Designated.SC.Std
open RAV NativeRunContracts RAGhostFree Nom SepAlg

theorem returns {V : RA.View Nat} {g m : RAV.Mem Nat} {B : Finset Nat} {x : Val Nat}
    (h : RPoolExits (mach Nat) (target program, Views.init V) g B x m) : x = .num 1 := by
  have safe := ((safety_effects_iff _ _).1 (native .part)).1
  obtain ⟨_, post⟩ := triple_of_native safe V emp g g ⟨⟨rfl, rfl⟩, cur_emp V⟩
    (join_comm (join_emp g))
  obtain ⟨U, exit⟩ := h.exitsV
  obtain ⟨_, y, _, _, _, eq, _, _, _, _, _, ⟨⟨_, _, q, _, hq, _⟩, _⟩, _⟩ := post B x U m exit ∅
  have val : q.1.1 ∈ (isNum (.var .z) 1).sat ((PUnit.unit, y) : (model Nat).env [Ty.base Std.SBase.val]) :=
    hq.1
  rw [mem_isNum, val_var_z] at val
  obtain ⟨π, he, _⟩ := Res.mk_eq_mk.1 eq
  have h1 : π • x = Val.num 1 := (congrArg Prod.fst he).trans val.1
  cases x with
  | num _ => exact h1
  | name _ => cases h1

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
