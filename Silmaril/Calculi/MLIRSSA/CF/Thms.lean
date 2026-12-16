module

public import Silmaril.Calculi.MLIRSSA.CF.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.CF.Native

public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Arith (Width Env)
open MLIR.Pure (OpSignature Eval)
open Isotope (Value)
open Calculi.SSABridge (typeCode recordRegion_typed)
open Calculi.SSABridge.Relational (Atom pack_injective)

variable {O : OpSignature} {I R : List Width} {D : List (List Width)}

theorem native_typed (g : Graph O D I R) :
    letI := Calculi.SSABridge.instHasTyOpTyBase (S := vocab O)
    (native g).HasType [typeCode (layout I)] [typeCode (layout R)] :=
  recordRegion_typed (lexical g).tr

theorem wordPacket_injective (ev : Eval O) : Function.Injective (wordPacket (R := R) ev) :=
  fun _ _ h => (payloadEquiv R).injective (pack_injective (interp ev) (layout R) h)

/-- Exact finite-return behavior on native λSSA, including the exit number. -/
theorem native_returns (ev : Eval O) (g : Graph O D I R) (x : Env I) (l : Nat)
    (v : Value (Atom (interp ev))) :
    jumps ev (native g) x l v ↔ l = 0 ∧ ∃ y, returns ev g x y ∧ wordPacket ev y = v :=
  Proofs.MLIRSSA.CF.native_returns ev g x l v

theorem native_iff (ev : Eval O) (g : Graph O D I R) (x : Env I) (y : Env R) :
    jumps ev (native g) x 0 (wordPacket ev y) ↔ returns ev g x y := by
  rw [native_returns]
  simp only [true_and, (wordPacket_injective ev).eq_iff, exists_eq_right]

/-- Divergence in Basic CF is exhaustion at every fuel. -/
theorem diverges_iff (ev : Eval O) (g : Graph O D I R) (x : Env I) :
    g.Diverges ev x ↔ ¬ ∃ l v, jumps ev (native g) x l v := by
  simp only [native_returns, returns, MLIR.CF.Cfg.Diverges, Option.eq_none_iff_forall_ne_some]
  aesop

end Silmaril.MLIRSSA.CF
