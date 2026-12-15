module

public import Silmaril.SSA.Krishnaswami.Tree.Fs.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Tree.Fs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Tree/Fs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

section Fs

variable {𝔸 : Type*} {S : ActSig.{u}} [∀ k, MulAction (FinPerm 𝔸) (S.Arg k)]
  [∀ k, MulAction (FinPerm 𝔸) (S.Ret k)] {X : Type u} [MulAction (FinPerm 𝔸) X]

theorem Tree.smul_fs (π : FinPerm 𝔸) (t : Tree S.R X) :
    π • Tree.fs 𝔸 t = Tree.fs 𝔸 (π • t) :=
  Tree.proof_smul_fs π t

end Fs

end SSA
