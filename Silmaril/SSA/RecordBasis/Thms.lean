module

public import Silmaril.SSA.RecordObstruction.Thms
import Silmaril.Proofs.SSA.RecordBasis.Dispatch

/-! # What a branch selector must preserve on simultaneous frames

New proofs for Neel Krishnaswami’s refined SSA. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RecordBasis

open Ref Nom SepAlg

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {k : S.LTy} {M U B : LTyR I Γ k}
    {h : RTm I Γ (.prod k k) (.lab k)} {γ : I.env Γ} {x : I.lab k} {p q f g w : W}

/-- A dispatcher that becomes the identity when its exits are folded must accept
both footprints at the same exit. It can use any instructions, loops and ghosts.
Partial semantic typing and agreement suffice. -/
theorem dispatch_overlap (em : I.M.Equivariant)
    (typed : TypLab (.prod M U) h B)
    (folded : AgreeLab (.slet (.pair .stoup .stoup) h) .stoup B)
    (hp : p ∈ B.at γ x) (hq : q ∈ B.at γ x) (jp : Join p f w) (jq : Join q g w) :
    (p ∈ M.at γ x ∧ q ∈ M.at γ x) ∨ (p ∈ U.at γ x ∧ q ∈ U.at γ x) :=
  Proofs.dispatch_overlap em typed folded hp hq jp jq

end SSA.RecordBasis
