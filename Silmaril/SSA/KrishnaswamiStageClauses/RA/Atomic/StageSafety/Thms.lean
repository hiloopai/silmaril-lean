module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageSafety.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStageClauses.RA.Atomic.StageSafety

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageSafety.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

/-- **The clause of an operation, for the relation of the stage.** -/
theorem aPart_op
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    _root_.SSA.Specified.Ref.SafeRel.Op (aPart T app) (aSpecs T app happ) :=
  proof_aPart_op happ

variable (T app) in
/-- **The safety relation of the stage, in the partial mode.** -/
noncomputable def aSafetyPart
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    _root_.SSA.Specified.Ref.Safety T (aSpecs T app happ) .part where
  toSafeRel := aPart T app
  knMono := aPart_knMono
  ret := aPart_ret
  cons := aPart_cons
  seq := aPart_seq
  frame := aPart_frame
  forget := aPart_forget happ
  loop _ := aPart_loop
  loopT h := nomatch h
  op := aPart_op happ
  observe := aPart_observe
  fork _ := aPart_fork
  forkT h := nomatch h
  join _ := aPart_join
  joinT h := nomatch h
  detach := aPart_detach
  newlock := aPart_newlock
  acquire := aPart_acquire
  release := aPart_release
  destroy := aPart_destroy

variable (T app) in
/-- **The moded safety relation of the stage**: the one relation at both modes. -/
noncomputable def aSafety
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    _root_.SSA.Specified.Ref.Safety.Moded T (aSpecs T app happ) :=
  (aSafetyPart T app happ).moded

end RAV.Atomic

end SSA.Designated
