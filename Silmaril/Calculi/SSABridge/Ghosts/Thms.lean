module

public import Silmaril.Calculi.SSABridge.Ghosts.Defs
public import Silmaril.Calculi.SSABridge.TypedParallel.Thms
import Silmaril.Proofs.Calculi.SSABridge.Ghosts

/-! # Total compilation of Neel Krishnaswami's assertion-bearing parallel calculus -/

public section

namespace Silmaril.Calculi.SSABridge.Parallel

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)
  {Γ : SSA.Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}

/-- Capturing a tuple and unpacking it preserves every source variable. -/
theorem unpack_tuple (γ : I.env Γ) : unpack I Γ (I.val (tuple Γ) γ) = γ :=
  Proofs.unpack_tuple I γ

theorem inject_den (a : Typed (original S) Γ A) (γ : I.env Γ) :
    evalWith I (fullInstructions I) (inject I a).typing (environment I γ) =
      evaluate I a.typing (environment I γ) :=
  Proofs.inject_den I a γ

theorem emit_total (t : SSA.Ref.RTm I Γ L P) : ((enriched I).emit t).isSome :=
  Proofs.emit_total I t

/-- A total compiler returning native syntax and the particular derivation
used to interpret that syntax. All ghost operations are available. -/
@[expose] def compile (t : SSA.Ref.RTm I Γ L P) : Typed (extended I) (P.ext Γ) L.erase :=
  ((enriched I).emit t).get (emit_total I t)

theorem emit_compile (t : SSA.Ref.RTm I Γ L P) : (enriched I).emit t = some (compile I t) :=
  (Option.some_get (emit_total I t)).symm

theorem compile_den (t : SSA.Ref.RTm I Γ L P) (γ : I.env (P.ext Γ)) :
    run I (compile I t) γ = source I t γ :=
  Proofs.enriched_den I t (emit_compile I t) γ

theorem compile_region (r : SSA.Ref.RTm I Γ L .reg) (γ : I.env Γ) :
    run I (compile I r) γ = r.den γ :=
  compile_den I r γ

theorem compile_label {K : S.LTy} (t : SSA.Ref.RTm I Γ L (.lab K)) (γ : I.env Γ) (e : I.lab K) :
    run I (compile I t) (γ, e) = t.den γ e :=
  compile_den I t (γ, e)

end Silmaril.Calculi.SSABridge.Parallel
