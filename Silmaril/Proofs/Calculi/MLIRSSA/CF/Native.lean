module

public import Silmaril.Calculi.MLIRSSA.CF.Defs

public section

namespace Silmaril.Proofs.MLIRSSA.CF

open Silmaril.MLIRSSA.CF
open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open Isotope (Value)
open Calculi.SSABridge.Relational (Atom record_iff)

variable {O : OpSignature} {I R : List Width} {D : List (List Width)}

theorem native_returns (ev : Eval O) (g : Graph O D I R) (x : Env I) (l : Nat)
    (v : Value (Atom (interp ev))) :
    jumps ev (native g) x l v ↔ l = 0 ∧ ∃ y, returns ev g x y ∧ wordPacket ev y = v := by
  unfold jumps native
  rw [record_iff]
  constructor
  · rintro ⟨hl, t, ht, hv⟩
    have hl' : l = 0 := Nat.lt_one_iff.mp hl
    subst l
    obtain ⟨n, y, hy, rfl⟩ := (lexical_returns ev g x t).mp ht
    exact ⟨rfl, y, ⟨n, hy⟩, Value.inr.inj hv⟩
  · rintro ⟨rfl, y, hy, rfl⟩
    exact ⟨Nat.zero_lt_one, resultTag ev y, (lexical_iff ev g x y).mpr hy, rfl⟩

end Silmaril.Proofs.MLIRSSA.CF
