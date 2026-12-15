module

public import Silmaril.SSA.Krishnaswami.Seg.SegRet.Thms
public import Silmaril.SSA.Krishnaswami.Par.AlongSeq.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Seg.SegBind

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegBind.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# What the runs of `c ; d` show is the sequencing of the segments (model 5.8; (G3), sequencing)

A run of `c ; d` beside `E` is a run of `c` to an exit and then a run of `d x` from the position
of the exit, or a run of `c` that does not exit (`SSA/Par/AlongSeq.lean`).  The sequencing of the
families takes an end `ν(B ∪ N). (x, p₁)` of the first, at a representative whose names are apart
from the second, and then the second at `x` from `p₁`, under the binder.  A run from the names
known has its names apart from them, so its end is such a representative.

* `segKnown_next`: the names known at the exit of a run, for the tree that goes on.
* `ext_segFam`: the extension of `x, p ↦ segFam E G (d x) p` at the class of an exit of a run.
* `segFam_bind`: `segFam E G (c ; d) = segFam E G c >>= fun x => segFam E G (d x)`.
* `segEl_bind`: so `segEl` keeps sequencing.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Machine

variable {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- The names known at the exit of a run, for the tree that goes on from it. -/
theorem segKnown_next {sd : Finset 𝔸} {d : X → FsTree 𝔸 S Y}
    (hd : FunSupports (↑sd : Set 𝔸) fun x => (d x).1) {D B N : Finset 𝔸} {x : X} {h₁ : W}
    {q₁ : E.FsQ} {q : E.FsQ} (hG : G ∪ supp q ⊆ D) (hsd : sd ⊆ D) (hx : supp x ⊆ D ∪ B ∪ N)
    (hh : supp h₁ ⊆ D ∪ B ∪ N) (hq : supp q₁ ⊆ G ∪ supp q ∪ N) :
    segKnown G (d x) (h₁, q₁) ⊆ D ∪ B ∪ N :=
  proof_segKnown_next hd hG hsd hx hh hq

/-- The extension of the family of the runs of `d x`, at a class whose bound names are apart from
the names of `E` and of `d`. -/
theorem ext_segFam (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) {sd : Finset 𝔸} {d : X → FsTree 𝔸 S Y}
    (hd : FunSupports (↑sd : Set 𝔸) fun x => (d x).1) {C D : Finset 𝔸} (hC : Disjoint C D)
    (hG : G ⊆ D) (hsd : sd ⊆ D) (x : X) (p : W × E.FsQ) :
    Seg.ext (fun x p => M.segFam E G (d x) p) (Res.mk C (x, p)) =
      Seg.nuO C (M.segFam E G (d x) p) :=
  proof_ext_segFam hE hI hW hN hd hC hG hsd x p

omit [NomSepAlg 𝔸 W] in
/-- A state of the environment that a run comes to has none of the names that the thread made
before. -/
theorem disjoint_supp_state {D B N N₂ : Finset 𝔸} {q q' : E.FsQ} (hG : G ∪ supp q ⊆ D)
    (hB : Disjoint B (D ∪ N)) (hN₂ : Disjoint N₂ B) (hq : supp q' ⊆ G ∪ supp q ∪ (N ∪ N₂))
    (z : E.FsQ ⊕ E.FsQ) (hz : supp (𝔸 := 𝔸) z = supp q') : Disjoint B (supp z) :=
  proof_disjoint_supp_state hG hB hN₂ hq z hz

/-- What the runs of `c ; d` show is the sequencing of what the runs of `c` show and what the
runs of each `d x` show. -/
theorem segFam_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) {sd : Finset 𝔸} {d : X → FsTree 𝔸 S Y}
    (hd : FunSupports (↑sd : Set 𝔸) fun x => (d x).1) (p : W × E.FsQ) :
    M.segFam E G (FsTree.bind c d) p =
      Seg.nbind (M.segFam E G c) (fun x p => M.segFam E G (d x) p) p :=
  proof_segFam_bind hE hI hW hN c hd p

/-- `segEl` keeps sequencing. -/
theorem segEl_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hN : E.Named G) (c : FsTree 𝔸 S X) {d : X → FsTree 𝔸 S Y} (hd : FsTree.Adm d) :
    segEl hE hI hW hN (FsTree.bind c d) =
      Seg.NSeg.bind (segEl hE hI hW hN c) fun x => segEl hE hI hW hN (d x) :=
  proof_segEl_bind hE hI hW hN c hd

end Machine

end SSA
