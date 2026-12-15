module

public import Silmaril.SSA.Krishnaswami.Seg.SegDagger.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegHom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# (G3): the morphism from the trees to the segments beside an environment (model 5.8)

`seg` takes a tree with finite support to what its runs beside `E` show: an element of the segments
of `E.nenv hN`, fixed by waiting on each side.  It is a morphism of monads with iteration: it keeps
the unit, sequencing and iteration.

* `Machine.seg`: the morphism, by `ElgotMonad.Hom.toFix`.
* `Machine.seg_app`: its family at a tree is `segFam E G c`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable (M : Machine 𝔸 S W) {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- **(G3).**  What the runs of a tree beside `E` show, as a morphism of monads with iteration
from the trees with finite support to the segments beside `E`. -/
noncomputable def seg (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) : ElgotMonad.Hom (fsTree 𝔸 S) (Seg.segN.{_, u} 𝔸 (E.nenv hN)) :=
  ElgotMonad.Hom.toFix (Seg.nseg 𝔸 (E.nenv hN).div) (Seg.waitS (E.nenv hN))
    (hw := Seg.waitS_waitS (E.nenv hN)) (K := fsTree 𝔸 S)
    (app := fun c => segEl hE hI hW hN c)
    (adm := fun hf => adm_segEl hE hI hW hN hf)
    (app_ret := fun x => segEl_ret hE hI hW hN x)
    (app_bind := fun c _ hd => segEl_bind hE hI hW hN c hd)
    (app_dagger := fun x hf => segEl_dagger hE hI hW hN x hf)
    Seg.Pt.pt

/-- The family of `seg` at a tree is what the runs of the tree show. -/
theorem seg_app (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) {X : Type u} [Nominal 𝔸 X] (c : FsTree 𝔸 S X) :
    ((M.seg hE hI hW hN).app c).1.1 = M.segFam E G c :=
  rfl

end Machine

end SSA
