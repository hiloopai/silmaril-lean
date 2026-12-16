module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageSafety.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageSafety.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

public section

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

theorem proof_aPart_op
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    _root_.SSA.Specified.Ref.SafeRel.Op (aPart T app) (aSpecs T app happ) := fun f => by
  cases f with
  | inl k => exact (Ref.SafeRel.opXAt_lift_iff _ _ _).2 (aPart_old k)
  | inr o =>
    cases o with
    | allocAt => exact aPart_allocAt happ
    | cas => exact aPart_cas happ
    | xchg => exact aPart_xchg_via_split happ
    | unshare => exact aPart_unshare happ

end RAV.Atomic

end SSA.Designated
