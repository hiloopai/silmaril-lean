module

public import Silmaril.SSA.Krishnaswami.Seg.SegBind.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegFixed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem proof_segEl_fixed (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) :
    (Seg.nseg 𝔸 (E.nenv hN).div).Fixed (Seg.waitS (E.nenv hN)) (segEl hE hI hW hN c) := by
  constructor
  · have h1 := segEl_bind hE hI hW hN (FsTree.ret (Seg.Pt.pt.{u}) : FsTree 𝔸 S Seg.Pt.{u})
      (FsTree.adm_const (X := Seg.Pt.{u}) c)
    rw [FsTree.ret_bind _ (FsTree.adm_const c), segEl_ret] at h1
    exact ((ElgotMonad.waitRet_bind (Seg.nseg 𝔸 (E.nenv hN).div) (Seg.waitS (E.nenv hN))
      Seg.Pt.pt ((Seg.nseg 𝔸 (E.nenv hN).div).adm_const (segEl hE hI hW hN c))).symm.trans
        h1.symm)
  · have h1 := segEl_bind hE hI hW hN c (FsTree.adm_ret (S := S) (X := X))
    rw [FsTree.bind_ret, funext fun x => segEl_ret hE hI hW hN x] at h1
    exact h1.symm

end Machine

end SSA
