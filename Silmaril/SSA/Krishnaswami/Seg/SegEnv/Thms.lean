module

public import Silmaril.SSA.Krishnaswami.Seg.SegEnv.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Seg.SegEnv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegEnv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u a

namespace SSA

open Nom SepAlg

variable {𝔸 : Type a} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]

namespace Env

/-- An environment with names, as the segments need it. -/
def nenv (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    Seg.NEnv 𝔸 (W × E.FsQ) (E.FsQ ⊕ E.FsQ) where
  G := G
  move := posMove E G
  cov p := Sum.inl p.2
  div := ⟨fun p => Sum.inr p.2, fun _ _ => rfl⟩
  move_eqv := by exact proof_posMove_eqv E hN
  cov_eqv _ _ := rfl
  fresh _ _ _ _ hm := hm.2.2.2
  made := by exact proof_posMove_made E hN

end Env

end SSA
