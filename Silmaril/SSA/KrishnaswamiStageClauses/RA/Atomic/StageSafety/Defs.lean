module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageAlloc.Thms
public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOld.Thms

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

variable (T app) in
/-- **The specifications of the stage.**  `happ`: the formula of a family at a value is
equivariant. -/
noncomputable def aSpecs
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    _root_.SSA.Specified.Ref.OpSpecs T where
  sp
    | .inl k => (oldSpec 𝔸 Fam k).lift T
    | .inr .allocAt => allocAtSpec T app happ
    | .inr .cas => casSpec T app happ
    | .inr .xchg => xchgSpec T app happ
    | .inr .unshare => unshareSpec T app happ
  fresh
    | .inl k => k = SEOpD16.alloc
    | .inr .allocAt => True
    | .inr _ => False

end RAV.Atomic

end SSA.Designated
