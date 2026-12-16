module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.SafetyModes.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.SafetyModes

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyModes.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

/-! ## The partial relation at the total mode -/

namespace SafeRel

variable {R : SafeRel T}

/-- `loop↓` from `loop`: the invariant is "at some value of the variant".  The body is asked with
the names of the variant known; they are forgotten. -/
theorem loopT_of_loop (hC : R.Cons) (hF : R.Forget) (hL : R.Loop) : R.LoopT :=
  proof_loopT_of_loop hC hF hL

/-- `fork↓` from `fork`: the child of `fork↓` ends with the token at the level of its formula,
which is a token. -/
theorem forkT_of_fork (hC : R.Cons) (hF : R.Fork) : R.ForkT :=
  proof_forkT_of_fork hC hF

/-- `join↓` from `join`: the token is in the frame. -/
theorem joinT_of_join (hJ : R.Join) : R.JoinT :=
  proof_joinT_of_join hJ

end SafeRel

/-- **A safety relation of the partial mode is one of the total mode**, on the same relation. -/
def Safety.toTot {Sg : Specs I} (𝒮 : Safety T Sg .part) : Safety T Sg .tot where
  toSafeRel := 𝒮.toSafeRel
  knMono := 𝒮.knMono
  ret := 𝒮.ret
  cons := 𝒮.cons
  seq := 𝒮.seq
  frame := 𝒮.frame
  forget := 𝒮.forget
  loop h := nomatch h
  loopT _ := SafeRel.loopT_of_loop 𝒮.cons 𝒮.forget (𝒮.loop rfl)
  op := 𝒮.op
  observe := 𝒮.observe
  fork h := nomatch h
  forkT _ := SafeRel.forkT_of_fork 𝒮.cons (𝒮.fork rfl)
  join h := nomatch h
  joinT _ := SafeRel.joinT_of_join (𝒮.join rfl)
  detach := 𝒮.detach
  newlock := fun hP _ hd => 𝒮.newlock hP (fun h => nomatch h) hd
  acquire := fun _ h => 𝒮.acquire (fun h => nomatch h) h
  release := fun _ h => 𝒮.release (fun h => nomatch h) h
  destroy := 𝒮.destroy

/-- The moded relation with the one relation at both modes. -/
def Safety.moded {Sg : Specs I} (𝒮 : Safety T Sg .part) : Safety.Moded T Sg where
  rel
    | .part => 𝒮
    | .tot => 𝒮.toTot
  forget := fun h => h

end Ref

end SSA.Designated
